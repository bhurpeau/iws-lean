#!/usr/bin/env python3
"""Comparaison normalisée d'un inventaire d'audit archivé et de son rejeu (HK5).

Usage :
    lake env lean scripts/<Audit>.lean > rejeu.txt 2>&1
    python3 scripts/compare_audit_inventory.py audits/<Audit>-lean-4.36.0.txt rejeu.txt [IWS.lean]

Script **nouveau** ; il ne lit ni ne modifie aucun script Lean d'audit, et ne remplace pas
`scripts/compare_abstract_audit.py` (G11b), propre au format de l'archive G11a.

Normalisation, identique pour les deux sources (différences de **format**) :
- retrait des préfixes `<fichier>:<l>:<c>: info:` et `info:` de la sortie brute de Lean ;
- recollage des listes repliées sur plusieurs lignes (`,` suivie d'un retour à la ligne) ;
- tri des listes d'axiomes `[...]` ;
- seules sont comparées les lignes de données : lignes à champs séparés par ` | `, lignes
  `'X' depends on axioms: [...]` et lignes de résumé contenant « audités » ou « constantes » ;
  les en-têtes descriptifs des archives sont ignorés.

Les lignes normalisées sont comparées comme **multi-ensembles**, constante par constante. Les
écarts restants sont classés :
- **attribution** : même ligne à ceci près qu'un champ égal à un nom de module `IWS.*` (liste
  lue dans `IWS.lean`) diffère : la constante, sa nature et ses axiomes sont identiques, seul le
  module auquel l'environnement l'attribue change ;
- **contenu** : tout autre écart (constante absente, nature ou axiomes différents).
Les résumés numériques diffèrent mécaniquement quand l'attribution change ; ils sont listés à part.
"""
import collections
import re
import sys


def load_modules(path):
    mods = set()
    for line in open(path, encoding="utf-8"):
        m = re.match(r"import (IWS\.[\w.]+)", line)
        if m:
            mods.add(m.group(1))
    return mods


def sort_lists(s):
    return re.sub(r"\[([^\[\]]*)\]",
                  lambda m: "[" + ", ".join(sorted(x.strip() for x in m.group(1).split(",")
                                                   if x.strip())) + "]", s)


def normalize(path):
    text = open(path, encoding="utf-8").read()
    text = re.sub(r"^[^\n]*?:\d+:\d+: info: ", "", text, flags=re.M)
    text = re.sub(r"^info: ", "", text, flags=re.M)
    text = re.sub(r",\n\s+", ", ", text)
    rows, summary = [], []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("--"):
            continue
        if re.match(r"^'.+' depends on axioms: \[.*\]$", line):
            rows.append(sort_lists(line))
        elif " | " in line:
            fields = [sort_lists(f.strip()) for f in line.split(" | ")]
            if any(k in line for k in ("TOTAL", "JALON", "MOD |", "PROFIL", " : ")) and \
                    not line.startswith("INV") and re.search(r"\d+ constantes|écrites \d+|\| \d+$", line):
                summary.append(" | ".join(fields))
            else:
                rows.append(" | ".join(fields))
        elif "audités" in line or re.search(r"\d+ constantes", line):
            summary.append(sort_lists(line))
    return collections.Counter(rows), summary


def attr_key(row, modules):
    return " | ".join("<module>" if f in modules else f for f in row.split(" | "))


def main(archive, replay, iws="IWS.lean"):
    modules = load_modules(iws)
    a, sa = normalize(archive)
    b, sb = normalize(replay)
    print(f"Archive : {sum(a.values())} lignes de données ; rejeu : {sum(b.values())}")
    only_a = list((a - b).elements())
    only_b = list((b - a).elements())
    ka = collections.defaultdict(list)
    kb = collections.defaultdict(list)
    for r in only_a:
        ka[attr_key(r, modules)].append(r)
    for r in only_b:
        kb[attr_key(r, modules)].append(r)
    attr, ca, cb = [], [], []
    for k in set(ka) | set(kb):
        xa, xb = ka.get(k, []), kb.get(k, [])
        n = min(len(xa), len(xb))
        attr += list(zip(xa[:n], xb[:n]))
        ca += xa[n:]
        cb += xb[n:]
    print(f"Différences d'ATTRIBUTION (même constante, module d'attribution différent) : {len(attr)}")
    for x, y in sorted(attr):
        print("  archive :", x)
        print("  rejeu   :", y)
    print(f"Différences de CONTENU, seulement dans l'archive : {len(ca)}")
    for r in sorted(ca):
        print("  -", r)
    print(f"Différences de CONTENU, seulement dans le rejeu : {len(cb)}")
    for r in sorted(cb):
        print("  +", r)
    if sa != sb:
        print("Résumés : archive / rejeu")
        for s_ in sa:
            print("  A", s_)
        for s_ in sb:
            print("  R", s_)
    else:
        print(f"Résumés identiques ({len(sa)} lignes)")
    ok = not ca and not cb
    print("VERDICT :", ("inventaires identiques en contenu"
                        + (" ; écarts d'attribution seulement" if attr else "")) if ok
          else "DIFFÉRENCES DE CONTENU")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
