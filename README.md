# IWS

Traduction en Lean 4 / mathlib de la preuve formelle de l'Annexe A d'IWS (*Inner World
System*), en suivant pas à pas la dérivation mathématique du `.tex` source, sans raccourci.

## Sources externes

Ce dépôt vendore (copie dans son propre arbre) deux morceaux de mathématiques formalisées
qui ne sont pas — ou pas encore — dans mathlib, plutôt que de les redémontrer de zéro.
Les fichiers concernés portent chacun leur propre en-tête de provenance ; ce qui suit en est
le résumé.

### Sherman-Morrison (`IWS/Core/ShermanMorrison.lean`)

Preuve formelle du théorème de Sherman-Morrison (inversion d'une matrice sous perturbation de
rang 1), utilisée pour les résultats de régularité du préconditionneur `M(τ)` (Annexe A,
« Régularité et dérivée de M »).

- Auteur : Michael J. Kane (`michael.kane@r-project.org`, ORCID 0000-0003-1899-6662)
- Co-auteur : Daniel Zelterman (`daniel.zelterman@yale.edu`, ORCID 0000-0003-0711-8688)
- Co-auteur : Aristotle (Harmonic) (`aristotle-harmonic@harmonic.fun`) — assistant de preuve IA
- Version Lean d'origine : `leanprover/lean4:v4.24.0`
- Mathlib d'origine (commit) : `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
- Project UUID d'origine : `72000105-cc0a-45d1-a3d9-9c2c76ac72d6`

### Carathéodory (`IWS/Vendor/Caratheodory.lean`, `IWS/Vendor/Caratheodory/Picard.lean`,
`IWS/Vendor/Caratheodory/Global.lean`)

Théorie de l'existence-unicité pour les EDO de Carathéodory (mesurables en `t`, pas
nécessairement continues), absente de mathlib (qui ne fournit que Picard-Lindelöf classique,
continu en `t`). Sert de brique de base pour formaliser l'existence-unicité *locale* de la
trajectoire hybride (Annexe A, « Existence et unicité locale »), via une adaptation
ball-restreinte (en cours) combinant ce matériel avec le motif de restriction en boule de
`IsPicardLindelof` de mathlib.

- Dépôt source : [`mcdoll/DynamicalSystems`](https://github.com/mcdoll/DynamicalSystems)
- Branche : `AdoHaha/DynamicalSystems:feat/caratheodory`
- Pull request : #69, « feat(Analysis/ODE/Caratheodory) », ouverte le 12 septembre 2026 par
  AdoHaha — **non mergée** au moment du vendoring (22 septembre 2026)
- Auteurs : Moritz Doll, Igor Zubrycki
- Licence : Apache 2.0 (en-têtes de copyright d'origine conservés dans chaque fichier)
- Mathlib d'origine (pin du fork) : `v4.35.0-rc2` (ce dépôt pin `v4.33.1`, voir
  `lakefile.toml` / `lean-toolchain`)
- Article associé : Moritz Doll, Iman Shames, *Foundations of Machine-Checked Control Theory
  in Lean*, arXiv:2607.19727 (2026)

Références mathématiques citées dans les fichiers eux-mêmes :

- Dalibor Pražák (2024), *Carathéodory theory of ODEs*, notes de cours, Charles University.
- Donal O'Regan (1997), *Existence Theory for Nonlinear Ordinary Differential Equations*,
  Mathematics and Its Applications 398, Kluwer Academic Publishers / Springer.
- Paulo M. de Carvalho-Neto, Cícero L. Frota, Pedro G. P. Torelli (2025),
  *A general version of Carathéodory's existence and uniqueness theorem*,
  arXiv:2505.24516 [math.CA].
- Filip Rindler (2018), *Calculus of Variations*, Universitext, Springer (Lemme 2.4).
