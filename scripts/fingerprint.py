"""The fingerprint of a record, a challenge, a definition or a statement, made from Lean's own export format (one JSON value per line), so that any program can
make the same one. No dependencies beyond Python 3.

  lake env lean --run scripts/Export.lean MODULE ... | python3 scripts/fingerprint.py KIND PROJECT TAG NAME [WORDS]

How it is made. H is SHA-256 in hex, of a JSON list written without spaces, in UTF-8, with nothing escaped that JSON lets stand.
1. A name is the list of its parts. The name of the library that all entries live in, `Organum`, is written `~` where it comes
   first, and so is the project's own name after it. So a fingerprint stays the same if the library gets another name, or when a
   project is published under a longer one.
2. A level: ["zero"], ["succ",H], ["max",H,H], ["imax",H,H] or ["param",name], each hashed.
3. A term: ["bvar",n], ["sort",H], ["const",name,H...], ["app",H,H], ["lam",H,H], ["pi",H,H], ["let",H,H,H], ["proj",name,n,H],
   ["nat",text] or ["str",text], each hashed; type before value before body. The names of bound variables are left out. Notes for
   Lean itself (mdata) are passed over.
4. A declaration: ["def",name,type,value], ["fact",name,type] for a theorem or an axiom, whose proof plays no part, or
   ["type",name,type,[[name,type,fields]...]] with its constructors and the names of their fields, each hashed. A record that
   something else speaks of is ["record",tag,name,type], with the tag of its maker: a correction by the same maker doesn't change what
   was asked about it, and the same words about somebody else's record are another challenge.
5. The body of a declaration is H of the sorted hashes of the declaration and of all that it reaches in the data given. Whatever else it
   reaches, such as Lean's own words, is there by its name. For a record's own fingerprint its value counts, and its name is
   written ["@"], so that its name can be made from it.
   A definition's own fingerprint, which a notice can name, is H of ["definition",body], and a proved statement's is
   H of ["statement",body]. The words above them don't count there.
6. A record's fingerprint is H of ["record",words,body], and a challenge's is H of ["challenge",words,body,limits]. The words are
   the text above it, with each stretch of white space as one space. The limits are null, or a JSON object as it was certified,
   with its keys in order."""
import hashlib, json, sys


ROOT = "Organum"


def digest(x): return hashlib.sha256(json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


class Data:
    """Exported declarations. `own` are the names of the project they are of, short and long."""
    def __init__(self, texts, own=(), tag=""):
        self.tag = tag      # of the maker of this project
        self.own, self.decls, self.home, self.cache = set(own), {}, {}, {}
        for t in texts: self.read(t)

    def read(self, text):
        names, levels, terms, used, heads = {0: ()}, {0: digest(["zero"])}, {}, {}, {}
        fields = {}      # the names of the variables a term binds first
        def name(i): return self.said(names[i])
        for line in text.splitlines():
            if not line.strip(): continue
            d = json.loads(line)
            if "in" in d:
                part, pre = (d["str"]["str"], d["str"]["pre"]) if "str" in d else (d["num"]["i"], d["num"]["pre"])
                names[d["in"]] = names[pre] + (part,)
            elif "il" in d:
                if "succ" in d: x = ["succ", levels[d["succ"]]]
                elif "param" in d: x = ["param", list(names[d["param"]])]
                else: x = [k := "max" if "max" in d else "imax", *(levels[i] for i in d[k])]
                levels[d["il"]] = digest(x)
            elif "ie" in d:
                i, (kind, v) = d["ie"], next((k, v) for k, v in d.items() if k != "ie")
                kids, own, head, bound = [], (), None, ()
                if kind == "mdata":
                    j = v["expr"]; terms[i], used[i], heads[i], fields[i] = terms[j], used[j], heads[j], fields[j]; continue
                if kind == "bvar": x = ["bvar", v]
                elif kind == "sort": x = ["sort", levels[v]]
                elif kind == "const": own, head = (names[v["name"]],), names[v["name"]]; x = ["const", name(v["name"]), *(levels[u] for u in v["us"])]
                elif kind == "app": kids, head = [v["fn"], v["arg"]], heads[v["fn"]]; x = ["app"]
                elif kind == "lam": kids = [v["type"], v["body"]]; x = ["lam"]
                elif kind == "forallE": kids, bound = [v["type"], v["body"]], (names[v["name"]], v["body"]); x = ["pi"]
                elif kind == "letE": kids = [v["type"], v["value"], v["body"]]; x = ["let"]
                elif kind == "proj": kids, own = [v["struct"]], (names[v["typeName"]],); x = ["proj", name(v["typeName"]), v["idx"]]
                elif kind == "natVal": x = ["nat", v]
                elif kind == "strVal": x = ["str", v]
                else: raise ValueError(f"unknown term {kind}")
                terms[i], heads[i], fields[i] = digest([*x, *(terms[k] for k in kids)]), head, bound
                used[i] = (own, tuple(kids))
            elif "meta" in d: continue
            else:
                (kind, v), = d.items()
                def reached(*roots):
                    out, seen, todo = set(), set(), list(roots)
                    while todo:
                        j = todo.pop()
                        if j in seen: continue
                        seen.add(j); own, kids = used[j]; out.update(own); todo += kids
                    return out
                if kind == "inductive":
                    ctors = {c["name"]: c for c in v["ctors"]}
                    def called(c):      # what its own fields are called, which says what they mean
                        out, t = [], fields[c["type"]]
                        while t:
                            n = t[0]; out.append(n[0] if len(n) == 1 and isinstance(n[0], str) else "_"); t = fields[t[1]]
                        return out[c["numParams"]:]
                    for t in v["types"]:
                        me, cs = names[t["name"]], [ctors[c] for c in t["ctors"]]
                        self.decls[me] = {"record": None, "said": digest(["type", self.said(me), terms[t["type"]], [[self.said(names[c["name"]]), terms[c["type"]], called(c)] for c in cs]]),
                                          "uses": reached(t["type"], *(c["type"] for c in cs))}
                        for c in cs: self.home[names[c["name"]]] = me
                    for r in v["recs"]: self.home[names[r["name"]]] = names[v["types"][0]["name"]]
                    continue
                if kind == "quot": continue
                me, (type_, value) = names[v["name"]], (v["type"], v.get("value"))
                fact, record = kind in ("thm", "axiom"), heads[type_] == (ROOT, "Record")
                self.decls[me] = {"record": digest(["record", self.maker(me), self.said(me), terms[type_]]) if record else None, "type": reached(type_),
                                  "said": digest(["fact", self.said(me), terms[type_]] if fact else ["def", ["@"] if record else self.said(me), terms[type_], terms[value]]),
                                  "uses": reached(type_) if fact else reached(type_, value)}

    def said(self, name):
        if not name or name[0] != ROOT: return list(name)
        return ["~", "~", *name[2:]] if len(name) > 1 and name[1] in self.own else ["~", *name[1:]]

    def maker(self, name):
        """The tag of whose record this is. Somebody else's project has it at the end of its name. In Organum's own library it is empty."""
        project = str(name[1]) if len(name) > 1 else ""
        tag = project.rpartition("_")[2]
        return self.tag if project in self.own else tag if len(tag) == 32 and not set(tag) - set("0123456789abcdef") else ""

    def definition(self, name): return (body := self.body(name)) and digest(["definition", body])

    def statement(self, name): return (body := self.body(name)) and digest(["statement", body])

    def record(self, name, words):
        body = self.body(name)
        return body and digest(["record", " ".join(words.split()), body])

    def challenge(self, name, words, limits=None):
        body = self.body(name)
        return body and digest(["challenge", " ".join(words.split()), body, limits])

    def body(self, name):
        """What the declaration with this name says, as one hash, or None if it isn't in the data."""
        root = next((n for n in self.decls if ".".join(map(str, n)) == name), None)
        if root is None: return None
        out, seen, todo = [], set(), [root]
        while todo:
            n = self.home.get(n := todo.pop(), n)
            if n in seen or n not in self.decls: continue
            seen.add(n)
            d = self.decls[n]
            asked = d["record"] and n != root
            out.append(d["record"] if asked else d["said"])
            todo += d["type"] if asked else d["uses"]
        return digest(sorted(out))


if __name__ == "__main__":
    kind, project, tag, name, *words = sys.argv[1:]
    data = Data([sys.stdin.read()], {project, f"{project}_{tag}"}, tag)
    print(getattr(data, kind)(name, *([" ".join(words)] if kind in ("record", "challenge") else [])))
