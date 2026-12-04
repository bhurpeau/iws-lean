# Programme H–K — HK3a : cadre topologique de l'annexe J

**Statut : validé** (message « Programme H–K — Validation de HK3a et ouverture de HK3b »).
Branche `annexe-hijk/hk3a`, issue de `4828cdb` (clôture documentaire de I).
Source : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`.
Dossier : `docs/HIJK/HK0_conception.md` § 4, amendé par A-2 et A-3. Périmètre : message
« Programme H–K — Validation de HK2, clôture de I et ouverture de HK3a », § 7 à 10.

---

## 1. Traduction

Le domaine réalisable `D_r`, muni de sa topologie relative, est un espace topologique `X`
quelconque. On l'instancie par `X = ↥D_r` pour `D_r ⊆ Q`. Aucune hypothèse n'est ajoutée : ni
connexité locale, ni variété, ni stratification, ni définissabilité o-minimale.

| Manuscrit | Lean (`namespace IWS.AnnexJ`) |
|---|---|
| `κ : D_r → 𝒦` | `κ : X → 𝒦`, `𝒦` quelconque |
| `C_k = int_{D_r}{κ = k}` | `sigOpen κ k := interior {q \| κ q = k}` |
| cellule : composante connexe non vide d'un `C_k` | `IsCellOf κ k C := ∃ q ∈ sigOpen κ k, C = connectedComponentIn (sigOpen κ k) q` ; `IsCell κ C := ∃ k, IsCellOf κ k C` |
| `K_κ = D_r ∖ ⋃ₖ C_k` | `seam κ := (⋃ k, sigOpen κ k)ᶜ` |
| `Σ = ∂_{D_r} A`, `A = Ω̂⁻¹{1}` | `respFront Ω := frontier (Ω ⁻¹' {true})` |
| J2 : `Ω̂\|_C = L_C ∘ E_C` | `CellFactorization Ω C L E := ∀ q : C, Ω q = L (E q)`, **hypothèse déclarée** |

Les cellules **ne sont pas supposées ouvertes**.

## 2. Résultats démontrés

### 2.1 Signatures et couture — `IWS/AnnexJ/Cells.lean`

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `isOpen_sigOpen` | `IsOpen (sigOpen κ k)` | — |
| `mem_sigOpen_iff` | `q ∈ sigOpen κ k ↔ ∀ᶠ q' in 𝓝 q, κ q' = k` | — |
| `disjoint_sigOpen` | `k ≠ k' → Disjoint (sigOpen κ k) (sigOpen κ k')` | — |
| `mem_seam_iff` | `q ∈ seam κ ↔ ¬ ∀ᶠ q' in 𝓝 q, κ q' = κ q` | — |
| `eventually_eq_of_not_mem_seam` | hors de `K_κ`, `κ` est localement constante | — |
| `seam_eq_setOf_isSwitch` | `seam κ = {q \| IsSwitch univ κ q}` | — |
| `isClosed_seam` | `IsClosed (seam κ)` | — |

`K_κ` est **exactement** le lieu où la signature n'est pas localement constante. Le manuscrit dit
seulement qu'il « contient » ces points.

### 2.2 Cellules, partition, décomposition

| Déclaration | Énoncé |
|---|---|
| `IsCellOf.subset`, `.nonempty`, `.isConnected` | `C ⊆ C_k`, `C` non vide et connexe |
| `IsCellOf.sig_eq`, `IsCellOf.unique` | `κ ≡ k` sur `C` ; la signature d'une cellule est unique |
| `IsCellOf.eq_of_mem` | `q ∈ C → C = connectedComponentIn (sigOpen κ k) q` |
| `IsCell.eq_of_mem`, `IsCell.disjoint_of_ne` | deux cellules qui se rencontrent sont égales ; sinon elles sont disjointes |
| `not_mem_seam_iff` | `q ∉ seam κ ↔ ∃ C, IsCell κ C ∧ q ∈ C` |
| `disjoint_seam_cell` | `IsCell κ C → Disjoint (seam κ) C` |
| `existsUnique_cell_of_not_mem_seam` | hors de `K_κ`, la cellule contenant le point est unique |
| `eq_seam_union_cells κ S` | `S = (S ∩ seam κ) ∪ ⋃ (C) (_ : IsCell κ C), S ∩ C` pour toute partie `S` |
| `respFront_decomposition κ Ω` | **`eq:annexe-J-decomposition`** : `Σ = Σ_K ∪ ⋃_C Σ_C` |

La décomposition est disjointe par `disjoint_seam_cell` et `IsCell.disjoint_of_ne`. C'est une
identité ensembliste, sans régularité.

### 2.3 Cellule, intérieur relatif, adhérence ; J6

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `sig_eq_of_mem_closure` | `C ⊆ C_k`, `q ∈ adh C`, `q ∈ C_j` ⇒ `j = k` | — |
| `IsCellOf.closure_inter_sigOpen` | `adh C ∩ C_k ⊆ C` (une cellule est fermée dans son `C_k`) | — |
| `IsCellOf.closure_subset` | **`adh C ⊆ C ∪ K_κ`** | — |
| `closure_inter_closure_subset_seam` | **J6** : `IsCellOf κ k C → IsCellOf κ k' C' → k ≠ k' → adh C ∩ adh C' ⊆ K_κ` | signatures différentes |
| `closure_respFront_pieces_subset_seam` | J6 pour les morceaux : `adh (S ∩ C) ∩ adh (S ∩ C') ⊆ K_κ` | signatures différentes |

J6 est **limité aux cellules de signatures différentes**. Rien n'est affirmé pour deux cellules de
même signature.

### 2.4 Propriétés relatives — `IWS/AnnexJ/Relative.lean`

- **Restriction des frontières sur l'intérieur relatif** (PD-J1) :
  ```lean
  theorem frontier_interior_cell (Ω : X → Bool) (C : Set X) :
      frontier ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set (interior C)) = (↑) ⁻¹' respFront Ω
  theorem frontier_sigOpen (Ω) (κ) (k) :
      frontier ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set (sigOpen κ k)) = (↑) ⁻¹' respFront Ω
  theorem IsCellOf.interior_subset_sigOpen : interior C ⊆ sigOpen κ k
  ```
  Ce résultat vaut pour toute partie `C` : il n'utilise que l'ouverture de l'intérieur relatif.
- **Point (1), première phrase, sous J2 déclarée** :
  ```lean
  theorem frontier_interior_cell_of_factor (hJ2 : CellFactorization Ω C L E) :
      (↑) ⁻¹' respFront Ω = frontier {q : interior C | L (E ⟨q, interior_subset q.2⟩) = true}
  ```
  Sur l'intérieur relatif, la frontière est déterminée par `L_C ∘ E_C`. Ni l'injectivité de
  `E_C` ni la continuité de `L_C` ne sont supposées.
- **Point (3), localisation des changements de signature** :
  ```lean
  theorem mem_seam_of_isSwitch (hγ : ContinuousWithinAt γ I t) (h : IsSwitch I (κ ∘ γ) t) :
      γ t ∈ seam κ
  ```
  Il suffit de la continuité du chemin **au point**, relativement à son domaine.
- **Point (2)** : `not_isSwitch_of_mapsTo_sigOpen` et `not_isSwitch_of_mapsTo_cell`. Un chemin qui
  reste dans une cellule, ou dans `C_k`, ne change pas de signature. Aucune continuité n'est
  requise.
- **Raccord avec I** (`cor:J-domaine-realisable`) :
  ```lean
  theorem respFront_restrict_subset (Dr : Set Q) (Ω : Q → Bool) :
      respFront (Ω ∘ ((↑) : Dr → Q)) ⊆ (↑) ⁻¹' respFront Ω
  theorem respFront_restrict_eq_iff (Dr : Set Q) (Ω : Q → Bool) :
      respFront (Ω ∘ ((↑) : Dr → Q)) = (↑) ⁻¹' respFront Ω ↔
        ∀ z : Dr, (z : Q) ∈ respFront Ω →
          z ∈ closure ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set Dr) ∧
            z ∈ closure ((↑) ⁻¹' (Ω ⁻¹' {true})ᶜ : Set Dr)
  ```
  Ces deux résultats réutilisent `frontier_preimage_val_subset` (HK1a) et
  `IWS.AnnexI.frontier_preimage_val_eq_iff` (HK2), sans redémonstration. La condition est
  l'accessibilité, dans `D_r`, des **deux régions de réponse**. Ce n'est pas une transversalité
  différentielle.

### 2.5 Témoins — `IWS/AnnexJ/Toy.lean`

- **V-J1, complété** :
  ```lean
  theorem nonopen_cell :
      IsCellOf κ₀ () {x₀} ∧ ¬ IsOpen ({x₀} : Set D) ∧ x₀ ∈ respFront Ω₀ ∧
        frontier ((↑) ⁻¹' (Ω₀ ⁻¹' {true}) : Set ({x₀} : Set D)) = ∅ ∧
        ((↑) ⁻¹' respFront Ω₀ : Set ({x₀} : Set D)).Nonempty ∧
        interior ({x₀} : Set D) = ∅
  ```
  Données : `D = {0} ∪ {1/(n+1)}`, `κ₀` constante, `A = {1/(2n+2)}`.
  - Le singleton `{0}` est **démontré** composante connexe : `connectedComponent_x₀`, qui utilise
    `Set.Countable.isTotallyDisconnected`. C'est donc une cellule, et elle n'est pas ouverte.
  - `0 ∈ Σ`, mais la frontière relative à la cellule de la trace de `A` est vide.
  - L'intérieur relatif de la cellule est vide.

  La restriction exacte vaut sur l'intérieur relatif, non sur la cellule.
- **Couture sans changement de signature** : `seam_without_switch`. Sur `ℝ²`, avec
  `κ₁ = 𝟏[0 ≤ y]`, le chemin `t ↦ (t, 0)` reste dans `K_κ`, et `κ₁ ∘ γ` n'a aucune bascule.
  L'appartenance à `K_κ` est nécessaire mais non suffisante.

**Distinction maintenue.** Trois notions restent séparées :
- rencontrer `K_κ` (appartenance) ;
- changer de signature (bascule de `κ ∘ γ`) ;
- changer d'issue (bascule de `Ω̂ ∘ γ`).

Aucun énoncé de HK3a ne relie la couture à un changement d'issue. Les quatre cas de
`annexe-J-independance` (J8) relèvent de HK3b.

## 3. Fichiers créés ou modifiés

| Fichier | Nature |
|---|---|
| `IWS/AnnexJ/Cells.lean` | créé (32 déclarations écrites) |
| `IWS/AnnexJ/Relative.lean` | créé (10) |
| `IWS/AnnexJ/Toy.lean` | créé (15) |
| `IWS.lean` | 3 imports ajoutés après ceux de `IWS.AnnexI` |
| `scripts/AuditHK3a.lean` | créé (même script, liste de modules adaptée) |
| `docs/HIJK/HK3a_rapport.md` | ce rapport |

Restent inchangés : les modules de G, HK1a, H et I, ainsi que les manuscrits et `tex/`.
`lakefile.toml` garde sa modification locale préexistante, qui n'est pas incluse.

## 4. Observations sur le manuscrit

- **PR-J-K (précision rédactionnelle, nouvelle).** Le manuscrit dit que `K_κ` « contient les points
  où la signature n'est pas localement constante ». En fait `K_κ` est **exactement** ce lieu
  (`mem_seam_iff`). Par suite, l'hypothèse (2) de `prop:J-pli-couture` (« `κ` localement constante
  hors de `K_κ` ») découle de la définition et n'est pas une hypothèse
  (`eventually_eq_of_not_mem_seam`).
- **CD-J6 (correction de démonstration ; qualifiée PR-J6 à la soumission).** La démonstration du point (4) dit que les
  adhérences sont « incluses dans le complément des intérieurs ». C'est inexact, puisque
  `adh C ⊇ C`. L'argument correct :
  - l'énoncé exact est `adh C ⊆ C ∪ K_κ` (`IsCellOf.closure_subset`) ;
  - pour deux signatures différentes, un point commun aux adhérences ne peut appartenir à aucun
    `C_j`, puisque `C_j` est ouvert.

  Pour deux cellules de **même** signature, le manuscrit ne donne pas d'énoncé, et rien n'est
  démontré. L'énoncé (4) lui-même est exact pour des signatures différentes.
- **PD-J1 confirmée.** L'égalité de restriction vaut sur `int_{D_r} C` et peut échouer sur `C`
  (V-J1 complété).
- **`cor:J-domaine-realisable`.** « Transversalité et non-coïncidence » se remplace par la condition
  nécessaire et suffisante d'accessibilité des deux régions de réponse, comme PR-I3 amélioré.
  C'est distinct de l'accessibilité des deux signes stricts (CN-J4 (3), HK3b).

Aucune correction nécessaire nouvelle n'est apparue en HK3a. CN-J4 relève de HK3b.

## 5. Écarts par rapport à HK0

| HK0 | HK3a | Motif |
|---|---|---|
| `closure_inter_open_disjoint` (prototype) | `sig_eq_of_mem_closure`, `IsCellOf.closure_subset`, `closure_inter_closure_subset_seam` | énoncé direct en termes de `C_k` ; renforcement `adh C ⊆ C ∪ K_κ` |
| V-J1 : composante connexe « à compléter » | démontrée (`connectedComponent_x₀`), avec non-ouverture et intérieur vide | demande A-3 et § 9 |
| (3) : `γ` continue | continuité au point, relative au domaine du chemin ; non-suffisance illustrée | hypothèse minimale |
| (2) : « immédiat » | sans continuité, pour toute application à valeurs dans `C_k` | — |
| J9 : « réutilise I8 » | égalité ⇔ accessibilité des deux régions (HK2) | caractérisation exacte |
| — | `mem_seam_iff`, `seam_eq_setOf_isSwitch` | nouveau (PR-J-K) |

Reportés à HK3b, conformément au § 7 : `g_C`, le pli, la seconde égalité du point (1) (CN-J4), la
condition différentielle suffisante, la classification C, K ou mixte des transitions (le type
mixte fait intervenir l'adhérence d'un pli cellulaire), J7 et J8. L'hypersurface locale n'est
pas formalisée.

## 6. Obligations ouvertes

- **OI-J1** : identifier `κ`, les `C_k` et `D_r` dans le modèle.
- **J2** : exhiber `E_C` et `L_C` sur chaque cellule considérée. La factorisation reste une
  hypothèse déclarée.
- **Chemins** : continuité au point de bascule considéré.
- **Raccord avec I** : accessibilité des deux régions de réponse dans `D_r`.
- OI-I*, OI-H* et OI-G restent ouvertes. Aucune vérification du modèle canonique n'est
  revendiquée.

## 7. Compilation et audits

| Contrôle | Résultat |
|---|---|
| `lake env lean` sur les 3 modules | sans erreur ni avertissement |
| `lake build` intégral | succès (6728 jobs) |
| `scripts/AuditHK3a.lean` | 66 constantes (53 théorèmes, 13 définitions) ; axiomes ⊆ {propext, Classical.choice, Quot.sound} ; aucun `sorryAx` |
| `scripts/AuditAxioms.lean` (global) | **1533** théorèmes (1480 + 53) ; aucun `sorryAx` |
| Non-régression | HK1a 28, HK1b 99, HK2 130 constantes, inchangés |

**Décomptes provisoires** :

| Unité | Déclarations écrites | Constantes auditées |
|---|---|---|
| HK3a | 57 | 66 |
| Cumul HK | 163 + 57 = **220** | 257 + 66 = **323** |

## 8. Difficultés

- **Mathématiques** : aucune bloquante. Deux observations, PR-J-K et CD-J6 (§ 4).
- **Techniques** (résolues) :
  - preuve de la composante connexe `{0}`, via la totale discontinuité des parties dénombrables
    de `ℝ` ;
  - arguments explicites pour `frontier_preimage_val_subset` (inférence de l'ensemble).

## 9. Prochain objectif

Après validation : commit et push de HK3a (hors `lakefile.toml`), puis HK3b sur autorisation (pli,
CN-J4, condition différentielle suffisante, J7 et J8).

## 10. Arbitrages de validation

- Validation des trois modules, des 57 déclarations écrites et des résultats rapportés ; aucune
  modification de preuve demandée. I est close dans son périmètre abstrait (`c2f2ea1`,
  `4828cdb`) ; la modification des commentaires d'`Activity.lean` est validée comme exclusivement
  documentaire.
- **PR-J-K** validée : `K_κ` est exactement le lieu de non-constance locale de la signature ; il est
  fermé dans `D_r` (`isClosed_seam`), sans propriété de dimension ni de régularité supplémentaire.
- **PR-J6 requalifiée en CD-J6** : correction de démonstration, énoncé inchangé.
- Distinctions maintenues : adhérence de la cellule ; débordement `adh C ∖ C` (inclus dans
  `K_κ`) ; frontière relative de la cellule (non incluse dans `K_κ` en général : pour la cellule
  non ouverte `{0}` du témoin V-J1, la frontière est `{0}` et `K_κ = ∅`) ; couture. J6 reste
  limité aux cellules de signatures différentes.
- Report dans `HK0_propositions.md` : PR-J-K (table PR), CD-J6 (table CD).
