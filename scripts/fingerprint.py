"""The fingerprint of a record, a challenge, a definition or a statement, made from Lean's own
export format (one JSON value per line), so that any program can make the same one. No dependencies
beyond Python 3.11 or later.

  lake env lean --run scripts/Export.lean MODULE ... \
    | python3 scripts/fingerprint.py KIND PROJECT TAG NAME [WORDS]

How it is made. H is SHA-256 in hex, of a JSON list written without spaces, in UTF-8, with nothing
escaped that JSON lets stand.
1. A name is the list of its parts. The name of the library that all entries live in, `Organum`, is
   written `~` where it comes first, and so is the project's own name after it. So a fingerprint
   stays the same if the library gets another name, or when a project is published under a longer
   one.
2. A level: ["zero"], ["succ",H], ["max",H,H], ["imax",H,H] or ["param",name], each hashed.
3. A term: ["bvar",n], ["sort",H], ["const",name,H...], ["app",H,H], ["lam",H,H], ["pi",H,H],
   ["let",H,H,H], ["proj",name,n,H], ["nat",text] or ["str",text], each hashed; type before value
   before body. The names of bound variables are left out. Notes for Lean itself (mdata) are passed
   over.
4. A declaration: ["def",name,type,value], ["fact",name,type] for a theorem or an axiom, whose proof
   plays no part, or ["type",name,type,[[name,type,fields]...]] with its constructors and the names
   of their fields, each hashed. A record that something else speaks of is ["record",tag,name,type],
   with the tag of its maker: a correction by the same maker doesn't change what was asked about it,
   and the same words about somebody else's record are another challenge.
5. The body of a declaration is H of the sorted hashes of the declaration and of all that it reaches
   in the data given. Whatever else it reaches, such as Lean's own words, is there by its name. For
   a record's own fingerprint its value counts, and its name is written ["@"], so that its name can
   be made from it.
   A definition's own fingerprint, which a notice can name, is H of ["definition",body], and a
   proved statement's is H of ["statement",body]. The words above them don't count there.
6. A record's fingerprint is H of ["record",words,body], and a challenge's is H of
   ["challenge",words,body,limits]. The words are the text above it, with each stretch of white
   space as one space. The limits are null, or a JSON object as it was certified, with its keys in
   order."""

import hashlib
import json
import sys

ROOT = "Organum"
HEX = set("0123456789abcdef")


def digest(x):
    text = json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(text.encode()).hexdigest()


def one_space(words):
    """The words with each stretch of white space as one space."""
    return " ".join(words.split())


class Data:
    """Exported declarations. `own` are the names of the project they are of, short and long."""

    def __init__(self, texts, own=(), tag=""):
        self.tag = tag  # of the maker of this project
        self.own = set(own)
        self.decls = {}  # by name: the hashes of what each says, and the names it reaches
        self.home = {}  # the type that each constructor and recursor belongs to
        for text in texts:
            self.read(text)

    def read(self, text):
        """Take in the declarations of one text in Lean's export format."""
        Reader(self).read(text)

    # --- names ---

    def said(self, name):
        """A name as it is hashed: without what the library and the project are called."""
        if not name or name[0] != ROOT:
            return list(name)
        if len(name) > 1 and name[1] in self.own:
            return ["~", "~", *name[2:]]
        return ["~", *name[1:]]

    def maker(self, name):
        """The tag of whose record this is. Somebody else's project has it at the end of its name.
        In Organum's own library it is empty."""
        project = str(name[1]) if len(name) > 1 else ""
        if project in self.own:
            return self.tag
        tag = project.rpartition("_")[2]
        return tag if len(tag) == 32 and HEX.issuperset(tag) else ""

    # --- fingerprints: None if there is no declaration with this name ---

    def definition(self, name):
        return self._fingerprint("definition", name)

    def statement(self, name):
        return self._fingerprint("statement", name)

    def record(self, name, words):
        return self._fingerprint("record", name, words)

    def challenge(self, name, words, limits=None):
        body = self.body(name)
        return body and digest(["challenge", one_space(words), body, limits])

    def _fingerprint(self, kind, name, words=None):
        body = self.body(name)
        return body and digest([kind, *([] if words is None else [one_space(words)]), body])

    def body(self, name):
        """What the declaration with this name says, as one hash, or None if there is none."""
        root = next((n for n in self.decls if ".".join(map(str, n)) == name), None)
        if root is None:
            return None
        hashes, seen, todo = [], set(), [root]
        while todo:
            found = todo.pop()
            found = self.home.get(found, found)
            if found in seen or found not in self.decls:
                continue
            seen.add(found)
            decl = self.decls[found]
            if decl["record"] and found != root:  # another record: whose it is, not what it holds
                hashes.append(decl["record"])
                todo += decl["type"]
            else:
                hashes.append(decl["said"])
                todo += decl["uses"]
        return digest(sorted(hashes))


class Reader:
    """Reads one text in Lean's export format into `data`. Every line gives a name, a level, a term
    or a declaration, and speaks of earlier ones by their number."""

    def __init__(self, data):
        self.data = data
        self.names = {0: ()}  # the parts of each name
        self.levels = {0: digest(["zero"])}
        self.terms = {}  # the hash of each term
        self.used = {}  # for each term: the names that stand in it itself, and the terms inside it
        self.heads = {}  # the constant that each term applies, if it is one
        self.bound = {}  # for each function type: the name of its variable, and the type after it

    def read(self, text):
        for line in text.splitlines():
            if not line.strip():
                continue
            d = json.loads(line)
            if "in" in d:
                self.read_name(d)
            elif "il" in d:
                self.read_level(d)
            elif "ie" in d:
                self.read_term(d)
            elif "meta" not in d:
                ((kind, value),) = d.items()
                self.read_declaration(kind, value)

    def said(self, i):
        return self.data.said(self.names[i])

    def read_name(self, d):
        if "str" in d:
            part, before = d["str"]["str"], d["str"]["pre"]
        else:
            part, before = d["num"]["i"], d["num"]["pre"]
        self.names[d["in"]] = (*self.names[before], part)

    def read_level(self, d):
        if "succ" in d:
            level = ["succ", self.levels[d["succ"]]]
        elif "param" in d:
            level = ["param", list(self.names[d["param"]])]
        else:
            kind = "max" if "max" in d else "imax"
            level = [kind, *(self.levels[i] for i in d[kind])]
        self.levels[d["il"]] = digest(level)

    def read_term(self, d):
        i = d["ie"]
        kind, v = next((k, v) for k, v in d.items() if k != "ie")
        if kind == "mdata":  # a note for Lean itself: the term is the one inside
            for known in (self.terms, self.used, self.heads, self.bound):
                known[i] = known[v["expr"]]
            return
        names, inside, head, bound = (), (), None, ()
        match kind:
            case "bvar":
                term = ["bvar", v]
            case "sort":
                term = ["sort", self.levels[v]]
            case "const":
                head = self.names[v["name"]]
                names = (head,)
                term = ["const", self.said(v["name"]), *(self.levels[u] for u in v["us"])]
            case "app":
                head = self.heads[v["fn"]]
                inside = (v["fn"], v["arg"])
                term = ["app"]
            case "lam":
                inside = (v["type"], v["body"])
                term = ["lam"]
            case "forallE":
                inside = (v["type"], v["body"])
                bound = (self.names[v["name"]], v["body"])
                term = ["pi"]
            case "letE":
                inside = (v["type"], v["value"], v["body"])
                term = ["let"]
            case "proj":
                names, inside = (self.names[v["typeName"]],), (v["struct"],)
                term = ["proj", self.said(v["typeName"]), v["idx"]]
            case "natVal":
                term = ["nat", v]
            case "strVal":
                term = ["str", v]
            case _:
                raise ValueError(f"unknown term {kind}")
        self.terms[i] = digest([*term, *(self.terms[j] for j in inside)])
        self.used[i], self.heads[i], self.bound[i] = (names, inside), head, bound

    def read_declaration(self, kind, v):
        if kind == "quot":
            return
        if kind == "inductive":
            self.read_type(v)
            return
        name, type_ = self.names[v["name"]], v["type"]
        is_fact = kind in ("thm", "axiom")
        is_record = self.heads[type_] == (ROOT, "Record")
        whose = ["record", self.data.maker(name), self.data.said(name), self.terms[type_]]
        if is_fact:  # its proof plays no part
            said, uses = ["fact", self.data.said(name), self.terms[type_]], self.reached(type_)
        else:
            value = v.get("value")
            written = ["@"] if is_record else self.data.said(name)
            said = ["def", written, self.terms[type_], self.terms[value]]
            uses = self.reached(type_, value)
        self.data.decls[name] = {
            "record": digest(whose) if is_record else None,
            "type": self.reached(type_),
            "said": digest(said),
            "uses": uses,
        }

    def read_type(self, v):
        """Types that are defined together, with their constructors."""
        constructors = {c["name"]: c for c in v["ctors"]}
        for t in v["types"]:
            name, own = self.names[t["name"]], [constructors[c] for c in t["ctors"]]
            parts = [[self.said(c["name"]), self.terms[c["type"]], self.fields(c)] for c in own]
            self.data.decls[name] = {
                "record": None,
                "said": digest(["type", self.data.said(name), self.terms[t["type"]], parts]),
                "uses": self.reached(t["type"], *(c["type"] for c in own)),
            }
            for c in own:
                self.data.home[self.names[c["name"]]] = name
        for r in v["recs"]:
            self.data.home[self.names[r["name"]]] = self.names[v["types"][0]["name"]]

    def fields(self, constructor):
        """What a constructor's own fields are called, which says what they mean."""
        out, bound = [], self.bound[constructor["type"]]
        while bound:
            name, after = bound
            out.append(name[0] if len(name) == 1 and isinstance(name[0], str) else "_")
            bound = self.bound[after]
        return out[constructor["numParams"] :]

    def reached(self, *roots):
        """Every name that stands in these terms, at any depth."""
        out, seen, todo = set(), set(), list(roots)
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            names, inside = self.used[i]
            out.update(names)
            todo += inside
        return out


def main():
    kind, project, tag, name, *words = sys.argv[1:]
    data = Data([sys.stdin.read()], {project, f"{project}_{tag}"}, tag)
    with_words = [" ".join(words)] if kind in ("record", "challenge") else []
    print(getattr(data, kind)(name, *with_words))


if __name__ == "__main__":
    main()
