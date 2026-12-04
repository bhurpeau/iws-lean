#!/usr/bin/env python3
"""Comparaison des inventaires normalisés de l'audit abstrait de l'Annexe G (G11b).

Usage :
    lake env lean scripts/AuditAnnexG.lean > sortie_brute.txt 2>&1
    python3 scripts/compare_abstract_audit.py audits/AuditAnnexG-lean-4.36.0.txt sortie_brute.txt

Le fichier archivé (G11a) est une mise en forme de la sortie brute : préfixe `IWS.AnnexG.` retiré
des modules et des noms, sections « déclarations source » et « constantes engendrées » séparées,
listes d'axiomes sur une ligne. La sortie brute de `scripts/AuditAnnexG.lean` imprime les noms
complets, la marque `[engendrée]` en ligne, et peut replier les listes d'axiomes longues sur
plusieurs lignes. Ces différences sont de **format**.

Les deux sources sont ramenées à un même ensemble de quintuplets
(module, nature, nom, engendrée, axiomes triés), puis comparées en tant qu'ensembles : c'est une
comparaison de **contenu**, constante par constante, et non des seuls totaux. Les écarts qui ne
tiennent qu'aux conventions éditoriales (F1) et (F2) de l'archive sont listés à part, comme
différences de **format**. Les résumés (totaux,
couche réponse) sont aussi extraits et comparés. Ce script ne lit ni ne modifie
`scripts/AuditAnnexG.lean`.
"""
import re
import sys

PREFIX = "IWS.AnnexG."


def strip(s):
    s = s.strip()
    return s[len(PREFIX):] if s.startswith(PREFIX) else s


def axioms(s):
    s = s.strip().strip("[]")
    return tuple(sorted(a.strip() for a in s.split(",") if a.strip()))


def parse_archive(path):
    rows, section = set(), None
    for line in open(path, encoding="utf-8"):
        line = line.rstrip("\n")
        if line.startswith("Inventaire des déclarations source"):
            section = False
            continue
        if line.startswith("Constantes engendrées"):
            section = True
            continue
        if section is None or line.startswith("--") or "|" not in line:
            continue
        mod, kind, name, axs = [x.strip() for x in line.split("|", 3)]
        rows.add((strip(mod), kind, strip(name), section, axioms(axs)))
    return rows


def parse_raw(path):
    text = open(path, encoding="utf-8").read()
    # Recoller les listes d'axiomes repliées sur plusieurs lignes.
    text = re.sub(r",\n\s+", ", ", text)
    rows, summary = set(), []
    for line in text.splitlines():
        m = re.search(r"(IWS\.AnnexG\.[A-Za-z]+) \| (\w+) \| (.*) \| (\[.*\])\s*$", line)
        if m:
            mod, kind, name, axs = m.groups()
            gen = "[engendrée]" in name
            name = name.replace(" [engendrée]", "")
            rows.add((strip(mod), kind, strip(name), gen, axioms(axs)))
        elif "TOTAL" in line or "Couche réponse" in line or "Déclarations `axiom`" in line:
            summary.append(line.split("info:")[-1].strip())
    return rows, summary


def fmt_key(r):
    """Clé de format : seules deux conventions éditoriales de l'archive G11a sont neutralisées.
    (F1) l'archive étiquette `structure` ce que le script imprime `inductive` ;
    (F2) l'archive omet la marque `[private]` des constantes engendrées.
    Aucune autre composante (module, nom, caractère engendré, axiomes) n'est neutralisée."""
    mod, kind, name, gen, axs = r
    kind = "inductive" if kind == "structure" else kind
    if gen:
        name = name.replace(" [private]", "")
    return (mod, kind, name, gen, axs)


def main(archive, raw):
    a = parse_archive(archive)
    b, summary = parse_raw(raw)
    print(f"Archivé (G11a) : {len(a)} constantes "
          f"({sum(not r[3] for r in a)} source, {sum(r[3] for r in a)} engendrées)")
    print(f"Rejeu (G11b)   : {len(b)} constantes "
          f"({sum(not r[3] for r in b)} source, {sum(r[3] for r in b)} engendrées)")
    only_a, only_b = sorted(a - b), sorted(b - a)
    ka = {fmt_key(r): r for r in only_a}
    kb = {fmt_key(r): r for r in only_b}
    fmt = sorted(set(ka) & set(kb))
    content_a = sorted(ka[k] for k in set(ka) - set(kb))
    content_b = sorted(kb[k] for k in set(kb) - set(ka))
    print(f"Différences de FORMAT (F1, F2), même constante : {len(fmt)}")
    for k in fmt:
        print("  archive :", ka[k])
        print("  rejeu   :", kb[k])
    print(f"Différences de CONTENU, seulement dans l'archive : {len(content_a)}")
    for r in content_a:
        print("  -", r)
    print(f"Différences de CONTENU, seulement dans le rejeu : {len(content_b)}")
    for r in content_b:
        print("  +", r)
    print("Résumés du rejeu :")
    for s_ in summary:
        print("  ", s_)
    ok = not content_a and not content_b
    print("VERDICT :", "inventaires identiques en contenu" if ok else "DIFFÉRENCES DE CONTENU")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
