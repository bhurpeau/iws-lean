# Annexe E — E1b : transport dynamique par l'interface R1

## Cadre

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-e/e1b`, issue de `annexe-e/e1` = `3e9576f` (E1 validé, poussé), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (message « Annexe E — Validation de E1b et ouverture de E2a »), sans
  modification de preuve. E-E-R1dyn est démontré dans le périmètre exact des théorèmes. Voir § 10.
- **Enrichissement** : E-E-R1dyn (dossier E0, V-E2, retenu). Il va **au-delà** du manuscrit,
  qui ne revendique que le transport quasi-statique (`prop:E-transport-seuil-R1`).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` (`6ec4905`) :
  - modèle couplé : l. 47–90 (`annexe-r1-modele`), écriture `q(t) g w` l. 76–84 ;
  - seuil `g⋆⁰ > 0` d'un modèle continu : l. 213–224 (`annexe-r1-transport-seuil`) ;
  - protection du repos et de la branche résistante : l. 314–379 (`annexe-r1-protection`) ;
  - absence d'hystérésis propre : l. 457–476 (`annexe-r1-absence-hysteresis`).
- **Résultats de D réutilisés** : `IWS/AnnexD/ForcedSystem.lean` (D0) et
  `IWS/AnnexD/RestStability.lean` (D2), ainsi que les modules génériques de C et d'`Analysis`
  (§ 4).

**Fichiers créés ou modifiés.**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/R1Coupled.lean` | **Créé** : 5 définitions, 28 théorèmes, 1 lemme `@[simp]`, 5 lemmes privés |
| `IWS/Analysis/BlockTriangular.lean` | **Créé** : module générique, 3 théorèmes, 2 lemmes privés (§ 5, écart E0-1) |
| `IWS.lean` | **Modifié** : deux lignes d'import (`IWS.Analysis.BlockTriangular`, `IWS.AnnexE.R1Coupled`) |
| `scripts/AuditE1b.lean` | **Créé** : audit ciblé des deux modules, sur le modèle de `AuditE1.lean` |
| `audits/AuditE1b-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E1b_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. `Permeability.lean` (E1) n'est pas modifié. Dans l'arbre principal,
`README.md` (CD0) et `lakefile.toml` sont intacts.

## 1. Le système couplé

**État** : `Z = (q, x, v, θ) ∈ ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`), coordonnées 0 à 3.

**Paramètres.**
- R1 : `P : R1Params` (`ρ`, `η`, `w`) avec `P.Hyp` (`ρ, η, w > 0`), comme en E1.
- Receveur : `lam γ₀ γ₁ α β ζ : ℝ`, ceux de `forcedParams` (D0).
- L'amplitude `w` de D est **identifiée** à `P.w` : c'est la même amplitude source
  `w = tanh(x_A)` (l. 66–84).

**Définitions** (`namespace IWS.AnnexE`, puis `R1Params`).

```lean
noncomputable def recv : ℝ⁴ →L[ℝ] ℝ³            -- (q, x, v, θ) ↦ (x, v, θ)

noncomputable def coupledField (g : ℝ) (Z : ℝ⁴) : ℝ⁴ :=
  !₂[P.field g (Z 0),
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 0,
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 1,
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 2]

noncomputable def coupledRest (g : ℝ) : ℝ⁴ := !₂[P.qInf g, 0, 0, P.gEffInf g * P.w / β]

noncomputable def coupledJac (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-P.aR g, 0, 0, 0;
    0, J 0 0, J 0 1, J 0 2;
    0, J 1 0, J 1 1, J 1 2;
    g * P.w, J 2 0, J 2 1, J 2 2]

def couplingCol (g : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; g * P.w]
```

**Fidélité.** Le receveur, à `q` gelé, est **exactement** le système forcé de D0 au couplage
`g q` : `forcedParams … (g q) w` place l'écriture `u = (g q) w = q g w` dans la trace, ce qui est
l'écriture du manuscrit (l. 76–84). Le champ de D n'est pas redéfini.

## 2. Résultats démontrés : signatures exactes

Notation : `sys : ContinuousSystem ℝ⁴ Unit Y` et
`hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z`.

### 2.1 Autonomie du sous-système `q`

```lean
theorem coupledField_q (g : ℝ) (Z : ℝ⁴) :
    P.coupledField lam γ₀ γ₁ α β ζ g Z 0 = P.field g (Z 0)
theorem recv_coupledField (g : ℝ) (Z : ℝ⁴) :
    recv (P.coupledField lam γ₀ γ₁ α β ζ g Z) =
      AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z)
theorem isSolution_of_isTrajectoryOn {Y : Type*} {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : …) {Z : ℝ → ℝ⁴} (hZ : sys.IsTrajectoryOn (fun _ => ()) Z (Ici 0)) :
    P.IsSolution g (fun t => Z t 0)
theorem tendsto_q_of_isTrajectoryOn (hP : P.Hyp) … {g : ℝ} (hg : 0 ≤ g) (hF : …)
    {Z : ℝ → ℝ⁴} (hZ : sys.IsTrajectoryOn (fun _ => ()) Z (Ici 0)) :
    Tendsto (fun t => Z t 0) atTop (𝓝 (P.qInf g))
```

La composante `q` de toute trajectoire est une solution de R1 au sens de E1 (`IsSolution`), donc
converge vers `q∞(g)` quel que soit l'état du receveur (`tendsto_of_isSolution`, E1).

### 2.2 Équilibres : correspondance avec D

```lean
theorem coupledField_eq_zero_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (Z : ℝ⁴) :
    P.coupledField lam γ₀ γ₁ α β ζ g Z = 0 ↔
      Z 0 = P.qInf g ∧ AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z) = 0
theorem recv_coupledRest (g : ℝ) :
    recv (P.coupledRest β g) = restPoint β (P.gEffInf g) P.w
theorem coupledField_coupledRest (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (hβ : 0 < β) :
    P.coupledField lam γ₀ γ₁ α β ζ g (P.coupledRest β g) = 0
theorem coupledRest_zero (hP : P.Hyp) : P.coupledRest β 0 = !₂[1, 0, 0, 0]
```

**Lecture.** Les équilibres du système couplé sont **exactement** les `(q∞(g), z)`, où `z` est
un équilibre du système forcé de D au couplage effectif asymptotique `g_eff^∞(g) = g q∞(g)`. En
particulier, le repos couplé se projette sur le repos de D en `g_eff^∞(g)`, et les équilibres de
la branche résistante de D en `g_eff^∞(g)` sont des équilibres couplés.

### 2.3 Jacobienne triangulaire par blocs

```lean
theorem coupledJac_eq_reindex (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    P.coupledJac g J =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks !![-P.aR g] 0 (P.couplingCol g) J)
theorem hasFDerivAt_coupledField (g : ℝ) {Z : ℝ⁴} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : HasFDerivAt (AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w))
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J) (recv Z)) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g J)) Z
theorem hasFDerivAt_field_of_pos (p : ScalarParams) (hlam : 0 ≤ p.lam) {z : ℝ³}
    (hz : 0 < z 2) :
    HasFDerivAt (AnnexC.field p) (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (jac p z)) z
theorem jac_forcedParams (G G' w : ℝ) (z : ℝ³) :
    jac (forcedParams lam γ₀ γ₁ α β ζ G w) z = jac (forcedParams lam γ₀ γ₁ α β ζ G' w) z
```

**Structure.** Avec l'ordre `(q | x, v, θ)` :

```
        ⎡ -a_R(g) │  0    0    0  ⎤
J_c  =  ⎢    0    │               ⎥ ,     a_R(g) = ρ + η g w,
        ⎢    0    │      J_D      ⎥
        ⎣  g w    │               ⎦
```

triangulaire **inférieure** par blocs : `q` agit sur `θ̇` par `∂θ̇/∂q = g w`, le receveur n'agit
pas sur `q`. `hasFDerivAt_coupledField` ne demande que la différentiabilité de Fréchet **au
point** du champ de D : aucune régularité `C¹` globale n'est supposée. La jacobienne de D ne
dépend pas du forçage (`jac_forcedParams`).

### 2.4 Propriétés spectrales

```lean
theorem eigen_coupledJac_iff (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
      μ = -(P.aR g : ℂ) ∨ ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ J.complexify *ᵥ y = μ • y
theorem isHurwitz_coupledJac_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g)
    (J : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearSystems.IsHurwitz (P.coupledJac g J) ↔ LinearSystems.IsHurwitz J
theorem hasEigenvalueRePos_coupledJac_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g)
    (J : Matrix (Fin 3) (Fin 3) ℝ) :
    HasEigenvalueRePos (P.coupledJac g J) ↔ HasEigenvalueRePos J
```

Le spectre couplé est `{-a_R(g)} ∪ spec J`. Le mode `q` est toujours stable (`-a_R(g) < 0` pour
`g ≥ 0`). La stabilité spectrale couplée équivaut donc à celle du receveur.

**Contenu spectral du repos de D** (D2) :

```lean
theorem gCrit_pos {lam β ζ w : ℝ} (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1)
    (hβ : 0 < β) (hw : 0 < w) : 0 < gCrit lam β ζ w
theorem isHurwitz_jac_restPoint {lam γ₀ γ₁ α β ζ w G : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁) (hβ : 0 < β)
    (hw : 0 < w) (hG : 0 ≤ G) (hGc : G < gCrit lam β ζ w) :
    LinearSystems.IsHurwitz (jac (forcedParams lam γ₀ γ₁ α β ζ G w) (restPoint β G w))
theorem hasEigenvalueRePos_jac_restPoint {lam γ₀ γ₁ α β ζ w G : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β) (hw : 0 < w)
    (hGc : gCrit lam β ζ w < G) :
    HasEigenvalueRePos (jac (forcedParams lam γ₀ γ₁ α β ζ G w) (restPoint β G w))
```

### 2.5 Transport dynamique de `g_c`

```lean
theorem hasFDerivAt_coupledField_coupledRest (hP : P.Hyp) (hlam : 0 ≤ lam) (hβ : 0 < β)
    {g : ℝ} (hg : 0 ≤ g) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g
        (jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w)
          (restPoint β (P.gEffInf g) P.w)))) (P.coupledRest β g)

theorem locallyExponentiallyStable_coupledRest (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ} (hF : …)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) (hg : 0 ≤ g) (hgc : P.gEffInf g < gCrit lam β ζ P.w) :
    sys.LocallyExponentiallyStable (P.coupledRest β g)

theorem unstable_coupledRest (hP : P.Hyp) {Y : Type*} {sys : ContinuousSystem ℝ⁴ Unit Y}
    {g : ℝ} (hF : …)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β) (hg : 0 ≤ g)
    (hgc : gCrit lam β ζ P.w < P.gEffInf g) :
    sys.Unstable (P.coupledRest β g)
```

**Lecture.** Pour la dynamique non linéaire complète `(q, x, v, θ)` :
- si `g_eff^∞(g) < g_c⁰`, le repos couplé est localement exponentiellement stable ;
- si `g_c⁰ < g_eff^∞(g)`, il est instable.

### 2.6 Corollaires : seuil transporté, cas protégé, cas `g = 0`

```lean
theorem locallyExponentiallyStable_coupledRest_of_lt_transported (hP : P.Hyp) … (hF : …)
    (hlam …) (hlow …) (hhigh …) (hγ₀ …) (hγ₁ …) (hβ : 0 < β)
    (hc : gCrit lam β ζ P.w < P.cap) (hg : 0 ≤ g)
    (hgT : g < P.transported (gCrit lam β ζ P.w)) :
    sys.LocallyExponentiallyStable (P.coupledRest β g)
theorem unstable_coupledRest_of_transported_lt (hP : P.Hyp) … (hF : …)
    (hlam …) (hlow …) (hhigh …) (hβ : 0 < β) (hc : gCrit lam β ζ P.w < P.cap)
    (hgT : P.transported (gCrit lam β ζ P.w) < g) :
    sys.Unstable (P.coupledRest β g)
theorem locallyExponentiallyStable_coupledRest_of_cap_le (hP : P.Hyp) … (hF : …)
    (hlam …) (hlow …) (hhigh …) (hγ₀ …) (hγ₁ …) (hβ : 0 < β)
    (hc : P.cap ≤ gCrit lam β ζ P.w) (hg : 0 ≤ g) :
    sys.LocallyExponentiallyStable (P.coupledRest β g)
theorem locallyExponentiallyStable_coupledRest_zero (hP : P.Hyp) … 
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ 0 Z)
    (hlam …) (hlow …) (hhigh …) (hγ₀ …) (hγ₁ …) (hβ : 0 < β) :
    sys.LocallyExponentiallyStable (!₂[1, 0, 0, 0] : ℝ⁴)
```

(`…` abrège les hypothèses déjà écrites en § 2.5, identiques mot pour mot.)

**Lecture.** Avec `g_c^{R1} = ρ g_c⁰/(ρ − η w g_c⁰)` (`P.transported (gCrit …)`) :
- **cas accessible** `g_c⁰ < ρ/(η w)` : stable pour `0 ≤ g < g_c^{R1}`, instable pour
  `g > g_c^{R1}` ;
- **cas protégé** `ρ/(η w) ≤ g_c⁰` : stable pour **tout** `g ≥ 0` ;
- **`g = 0`** : le repos `(1, 0, 0, 0)` est stable.

**Seuil strictement positif.** Les corollaires de transport strict utilisent les théorèmes de E1
qui exigent `0 < g⋆⁰` (E1, § 10). Ici, `g⋆⁰ = g_c⁰` est **automatiquement** strictement positif
sous les hypothèses de D2 (`gCrit_pos`) : aucune hypothèse de positivité n'est ajoutée, et le
cas d'un seuil nul ne se présente pas. Le manuscrit pose d'ailleurs `g⋆⁰ > 0` (l. 217–221).

### 2.7 Transport spectral de la condition de Hopf

```lean
theorem hasFDerivAt_coupledField_of_pos (hlam : 0 ≤ lam) (g : ℝ) {Z : ℝ⁴} (hθ : 0 < Z 3) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
        (P.coupledJac g (jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z)))) Z
theorem hopf_spectral_coupledJac (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hb : charCoeff₂ J * charCoeff₁ J = charCoeff₀ J) (h₁ : 0 < charCoeff₁ J) (μ : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
      μ = -(P.aR g : ℂ) ∨ μ = -charCoeff₂ J ∨ μ = (√(charCoeff₁ J) : ℝ) * Complex.I ∨
        μ = -((√(charCoeff₁ J) : ℝ) * Complex.I)
theorem hopf_spectral_coupled_equilibrium (hP : P.Hyp) (hlam : 0 ≤ lam) {g : ℝ} (hg : 0 ≤ g)
    {Z : ℝ⁴} (hZ : P.coupledField lam γ₀ γ₁ α β ζ g Z = 0) (hθ : 0 < Z 3) :
    let J := jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z)
    (Z 0 = P.qInf g ∧
      AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z) = 0) ∧
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g J)) Z ∧
    (charCoeff₂ J * charCoeff₁ J = charCoeff₀ J → 0 < charCoeff₁ J → ∀ μ : ℂ,
      ((∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
        μ = -(P.aR g : ℂ) ∨ μ = -charCoeff₂ J ∨ μ = (√(charCoeff₁ J) : ℝ) * Complex.I ∨
          μ = -((√(charCoeff₁ J) : ℝ) * Complex.I)))
```

**Ordre des étapes.**
1. **Correspondance des équilibres** : un équilibre couplé de trace `θ > 0` est
   `(q∞(g), z)`, où `z` est un équilibre de D au couplage `g_eff^∞(g)`.
2. **Différentiabilité** en cet équilibre, de jacobienne `coupledJac g (jac z)`.
3. **Transfert spectral** : si `jac z` vérifie la condition spectrale de Hopf de D
   (`hopf_spectral_condition`, D7), la jacobienne couplée a pour valeurs propres exactement
   `-a_R(g)`, `-c₂` et `±i√c₁`. La paire imaginaire est conservée ; le mode `q` n'ajoute qu'une
   valeur propre réelle strictement négative.

**Portée exacte de D7 conservée.** `hopf_spectral_condition` est une caractérisation spectrale
d'une matrice `3 × 3`. Son transport est une caractérisation spectrale d'une matrice `4 × 4`.
Ni transversalité, ni premier coefficient de Lyapunov, ni bifurcation, ni orbite périodique, ni
stabilité d'orbite ne sont revendiqués. La valeur `g_H⁰` n'est pas définie en Lean (ni en D, ni
ici).

## 3. Les trois transports

| Transport | Énoncé | Module | Statut |
|---|---|---|---|
| **Quasi-statique** | `g_eff^∞(g) = g⋆⁰ ⇔ g = g⋆^{R1}` ; inaccessibilité | E1 (`Permeability`) | Manuscrit (`prop:E-transport-seuil-R1`) |
| **Dynamique local** | Stabilité / instabilité du repos du système couplé `(q, x, v, θ)` de part et d'autre de `g_c^{R1}` | E1b (`R1Coupled`) | Enrichissement E-E-R1dyn |
| **Spectral** | Spectre `{-a_R} ∪ spec J_D` ; condition spectrale de Hopf transportée | E1b (`R1Coupled`) | Enrichissement E-E-R1dyn |

Le transport quasi-statique porte sur le **couplage asymptotique**. Le transport dynamique
porte sur la **stabilité locale du repos couplé**. Le transport spectral porte sur le **spectre
de la jacobienne** en un équilibre couplé. Aucun des trois n'entraîne les autres hors des
énoncés ci-dessus.

## 4. Résultats réutilisés

| Résultat | Module | Usage en E1b |
|---|---|---|
| `forcedParams`, `field` (de C), `restPoint`, `gCrit` | D0, D2 | Définition du champ couplé, du repos, du seuil |
| `r0_lt_tauIgn_iff`, `tauIgn_lt_r0_iff` | D2 | Seuil `g_c⁰` ↔ trace au repos |
| `zeta_lt_mpar_of_lt_tauIgn`, `mpar_lt_zeta_of_tauIgn_lt`, `mpar_tauIgn` | C (`Equilibria`) | Signe de `m(r₀) − ζ` |
| `charCoeffs_jac_equilibrium`, `jac`, `fieldPlus`, `hasFDerivAt_fieldPlus`, `contDiff_fieldPlus`, `field_eq_fieldPlus` | C (`ScalarSystem`) | Coefficients caractéristiques, jacobienne, régularité locale |
| `hasFDerivAt_field_zero`, `jac_zero` | C (`ScalarSystem`) | **Cas `g = 0`** : différentiabilité ponctuelle à trace nulle |
| `isHurwitz_fin_three_of_routhHurwitz`, `exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg` | `Analysis/RouthHurwitz` | Routh–Hurwitz `3 × 3` |
| `locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz` | `Analysis/LocalLinearization` | Branche stable, différentiabilité ponctuelle |
| `unstable_of_contDiffOn_ball_of_hasEigenvalueRePos` | `Analysis/LocalLinearization` (s'appuie sur `LocalChetaev`) | Branche instable, `C¹` sur une boule |
| `eigenpair_reindex`, `isHurwitz_reindex_iff`, `hasEigenvalueRePos_reindex_iff`, `HasEigenvalueRePos` | `Analysis/BlockDiagonalization` | Renumérotation `Fin 1 ⊕ Fin 3 ≃ Fin 4` |
| `hopf_spectral_condition` | `Analysis/HopfSpectral` (D7) | Transport spectral de Hopf |
| `IsSolution`, `tendsto_of_isSolution`, `field_eq_zero_iff`, `field_eq`, `aR_pos`, `qInf_zero`, `qInf_pos`, `gEffInf_nonneg`, `gEffInf_lt_iff_lt_transported`, `gEffInf_eq_iff_eq_transported`, `transported_pos`, `gEffInf_lt_of_cap_le` | E1 (`Permeability`) | Sous-système `q`, seuil transporté, cas protégé |

**Hypothèses de D2 : ni affaiblies ni renforcées.**

| Théorème E1b | Hypothèses de D2 reprises | Substitution | Hypothèses ajoutées |
|---|---|---|---|
| `locallyExponentiallyStable_coupledRest` | `hlam`, `hlow`, `hhigh`, `hγ₀`, `hγ₁`, `hβ`, `hw`, `hg`, `hgc` | `g ↦ g_eff^∞(g)`, `w ↦ P.w` ; `hw` vient de `hP.w_pos` ; `0 ≤ g_eff^∞(g)` vient de `hg : 0 ≤ g` | `hP` (R1), `hg : 0 ≤ g` (modèle R1, l. 60) |
| `unstable_coupledRest` | `hlam`, `hlow`, `hhigh`, `hβ`, `hw`, `hgc` | idem | `hP`, `hg : 0 ≤ g` |

L'hypothèse `0 ≤ g` est celle du modèle R1 (l. 58–62) ; elle sert à la positivité de `a_R(g)`
et à l'équation d'équilibre de `q`. Comme dans D2, `hγ₀` et `hγ₁` ne servent pas à
l'instabilité.

## 5. Écarts avec E0 et points à signaler

**E0-1 — Bloc triangulaire, et non diagonal.** E0 (V-E2, tableau des réutilisations) annonçait
que la structure triangulaire serait traitée par `isHurwitz_fromBlocks_zero_iff` et
`HasEigenvalueRePos.fromBlocks_*`. Ces lemmes de `BlockDiagonalization` ne couvrent que le cas
**diagonal** par blocs (`C = 0`). Or le bloc de couplage `∂θ̇/∂q = g w` est non nul pour `g > 0`.
- **Solution** : nouveau module générique `IWS/Analysis/BlockTriangular.lean`, sans modifier
  `BlockDiagonalization` (certifié). Il établit que le spectre de `[[A, 0], [C, D]]` est
  `spec A ∪ spec D` (`eigen_fromBlocks_lower_iff`), et les deux corollaires Hurwitz et
  `HasEigenvalueRePos`.
- **Point non trivial** : une valeur propre de `A` est valeur propre de `M` même si elle n'est
  pas valeur propre de `D` ; on complète alors le vecteur propre par `(μ − D)⁻¹ C x`.
- C'est une **erreur de E0** (mauvaise identification de l'outil), sans effet sur les énoncés.

**E0-2 — Contenu spectral de D2 non exposé.** Les théorèmes de D2 portent sur un système de
`ℝ³` ; leur conclusion (stabilité, instabilité) ne s'applique pas telle quelle au système couplé
de `ℝ⁴`, et la stabilité d'un sous-système ne se transporte pas formellement à la cascade sans
linéarisation. D2 n'expose pas de lemme spectral : la vérification de Routh–Hurwitz est **dans
le corps** de ses preuves.
- **Solution** : `isHurwitz_jac_restPoint` et `hasEigenvalueRePos_jac_restPoint` refont cette
  vérification (une dizaine de lignes), avec **les mêmes lemmes** que D2. C'est une reprise
  partielle d'un corps de preuve, imposée par l'interface : modifier D2 pour exposer le lemme
  toucherait un module certifié.
- **Différence de traitement** : D2 traite `g = 0` à part (origine, `locallyExponentiallyStable_origin`).
  Ici, l'argument de Routh–Hurwitz couvre `G = 0` directement (`m(0) = 1 > ζ`) ; seule la
  différentiabilité distingue `g = 0`.
- **Suggestion** (consolidation ultérieure, non engagée) : factoriser en D un lemme spectral
  public, dont D2 et E1b découleraient.

**E0-3 — Différentiabilité.** E0 prévoyait que `g = 0` serait traité « par la branche stable
sous différentiabilité ponctuelle, ou exclu ». Il est **traité** : au repos `(1, 0, 0, 0)`, la
trace est nulle, le champ n'est `C¹` sur aucun voisinage, et `hasFDerivAt_field_zero` (C) donne
la différentiabilité ponctuelle. Le cas `g = 0` de l'instabilité ne se présente pas :
l'instabilité exige `g_eff^∞(g) > g_c⁰ > 0`.

**Aucune difficulté mathématique nouvelle.** Aucune insuffisance du manuscrit n'est apparue.

## 6. Ce qui n'est pas affirmé

- **Rien au seuil critique** `g_eff^∞(g) = g_c⁰`, c'est-à-dire `g = g_c^{R1}` dans le cas
  accessible. Ni D2 ni E1b n'y ont de résultat.
- **Rien** sur les bassins d'attraction, les allumages transitoires, la persistance après
  découplage, l'appropriation effective.
- **Pas d'absence d'hystérésis du système couplé.** `noHysteresis` (E1) porte sur le seul
  sous-système `q`. Le receveur forcé peut avoir des équilibres coexistants : la correspondance
  `coupledField_eq_zero_iff` les transporte tels quels.
- **Hopf** : spectral seulement (§ 2.7).
- **Domaine** : les notions de stabilité de LeanForControl portent sur les trajectoires de
  `ℝ⁴`. L'invariance de `[0, 1]` (E1) n'est pas utilisée ; la stabilité est locale, au voisinage
  de `q∞(g) ∈ (0, 1]`.
- **Aucune valeur numérique** de seuil (`g_c⁰ = 0,0327`, `g_H⁰ = 0,1285`, `ρ/(η w) = 0,0510`).

## 7. Correspondance avec le manuscrit

| Manuscrit | Lignes | Lean | Statut |
|---|---|---|---|
| Écriture `q(t) g w` dans la trace | 76–84 | `coupledField`, `recv_coupledField` | Définition fidèle |
| `q` n'est pas influencé par le receveur (implicite dans le modèle) | 50–62 | `coupledField_q`, `isSolution_of_isTrajectoryOn`, `tendsto_q_of_isTrajectoryOn` | Démontré |
| Seuil `g⋆⁰ > 0` d'un modèle continu | 217–224 | `gCrit_pos` (pour `g_c⁰`) | Démontré |
| Protection du repos, `ρ/(η w) ≤ g_c⁰` | 319–331 | `locallyExponentiallyStable_coupledRest_of_cap_le` | **Renforcé** : quasi-statique (E1) → dynamique local |
| `g_c⁰ < ρ/(η w)` : le repos peut perdre sa stabilité | 333–346 | `unstable_coupledRest_of_transported_lt` | **Renforcé** : dynamique local |
| Protection de la branche résistante | 333–379 | `protection_resistant` (E1) ; `hopf_spectral_coupled_equilibrium` | Quasi-statique (E1) ; transport spectral (E1b) |
| Absence d'hystérésis **propre** | 457–476 | `noHysteresis` (E1) ; aucune extension au couplé | Portée conservée (PR-E-hyst) |

## 8. Compilation et audits

**Compilation.**
- `lake env lean` sur `R1Coupled.lean` et `BlockTriangular.lean` : aucune erreur, aucun
  avertissement (ni de preuve, ni de style, ni d'import).
- `lake build` intégral dans l'arbre E : **succès, 6766 jobs** (6762 en E1 ; + 4 : les deux
  modules et leurs artefacts).
- Aucun `sorry`, `admit`, `axiom`, `maxHeartbeats` ni `maxRecDepth`.

**Audit ciblé** (`lake env lean scripts/AuditE1b.lean`, archive
`audits/AuditE1b-lean-4.36.0.txt`, reproductible octet pour octet) :
- **41 constantes** : 38 de `IWS.AnnexE.R1Coupled`, 3 de `IWS.Analysis.BlockTriangular` ;
- **36 objets `theorem`** : 28 théorèmes écrits de `R1Coupled`, 3 de `BlockTriangular`,
  1 lemme `@[simp]` écrit (`recv_apply`), 4 équations `eq_1` engendrées (`coupledField`,
  `coupledJac`, `coupledRest`, et `gEffInf` : l'équation d'une définition de E1, engendrée à
  la demande dans `R1Coupled`, lui est attribuée) ;
- **5 définitions** : `recv`, `coupledField`, `coupledRest`, `coupledJac`, `couplingCol` ;
- les 7 lemmes privés (5 + 2) sont exclus de l'inventaire, comme dans les audits antérieurs ;
- **axiomes** : les 41 constantes dépendent au plus de `{propext, Classical.choice,
  Quot.sound}`. Aucun `sorryAx`.

**Déclarations écrites** (pour l'audit exhaustif E4) : 44 = 5 définitions + 31 théorèmes
(28 + 3) + 1 lemme `@[simp]` + 7 lemmes privés.

**Audit global** (`scripts/AuditAxioms.lean`) : **2114 théorèmes IWS** ; `2114 − 2078 = 36`,
exactement les 36 objets `theorem` de l'audit ciblé. Axiomes `[Quot.sound, Classical.choice,
propext]` ; `sorryAx` : aucun.

**Non-régression : rejeu des 26 scripts d'audit**, avec les outils de B4.

| Résultat | Scripts |
|---|---|
| Identiques octet pour octet | `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl` (11) |
| Identiques en contenu | `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditLCertification`, `AuditScalarInstance` (11) |
| Écarts **historiques** (B4), inchangés | `AuditAxioms`, `AuditHKCertification`, `AuditScalarCertification` (3) |
| Nouveau | `AuditE1b` (1) |

- `AuditE1` est identique octet pour octet à son archive : E1 est inchangé.
- `AuditHKCertification` et `AuditScalarCertification` : sorties **identiques** à celles du
  rejeu E1, donc aux écarts historiques consignés en B4.
- `AuditAxioms` : seule la ligne de résumé diffère du rejeu E1 (2078 → 2114) ; le reste est
  l'écart historique de B4.
- **Aucun écart nouveau.**

**Intégrité.**
- Arbre principal : `README.md` (CD0) et `lakefile.toml` modifiés, non commités ; empreinte du
  diff de `lakefile.toml` inchangée (`6c154e3c…`).
- Tags : 8 locaux, 7 publiés, inchangés. Dépôt IWS propre à `a129eb6`.

## 9. Prochain objectif

E2a (interface R2 : pression, seuil `g_K`, borne `p(t) ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})`),
sur la branche `annexe-e/e2a`.

## 10. Validation

**Décision.** `R1Coupled.lean`, `BlockTriangular.lean`, le présent rapport et les éléments
d'audit associés sont validés. E-E-R1dyn est considéré comme **démontré dans le périmètre exact
des théorèmes** du § 2. Aucune modification de preuve n'est demandée ni effectuée.

**Écarts avec E0 (validés).**
- **E0-1.** Les outils de blocs **diagonaux** identifiés en E0 (`isHurwitz_fromBlocks_zero_iff`,
  `HasEigenvalueRePos.fromBlocks_*`) sont **insuffisants** : la jacobienne couplée est
  triangulaire inférieure, de bloc de couplage `g w ≠ 0` pour `g > 0`. La création de
  `IWS/Analysis/BlockTriangular.lean` est validée.
- **E0-2.** La reprise limitée des vérifications spectrales de D2 (`isHurwitz_jac_restPoint`,
  `hasEigenvalueRePos_jac_restPoint`), imposée par l'interface actuelle de D2, est validée.
- **Possibilité de maintenance, non engagée** : factoriser en D un lemme spectral public du
  repos, dont D2 et E1b découleraient. Aucun module de D n'est modifié.

**Portée.**
- Les trois transports (quasi-statique, dynamique local, spectral) restent distincts (§ 3).
- Rien au seuil critique ; le transport spectral de Hopf n'est pas un théorème de bifurcation.
- Rien sur les bassins, les allumages transitoires, l'appropriation ou l'absence d'hystérésis
  du système couplé.
- La stabilité locale du repos **asymptotique** n'exclut pas les effets **transitoires** de la
  fenêtre initiale (E1, `excess_pos`) : tant que `q(t) > q∞(g)`, le couplage effectif
  instantané `g q(t)` dépasse `g_eff^∞(g)`.

**Comptes retenus (provisoires, à réconcilier en E4).**

| Jalon | Déclarations écrites | Constantes ciblées | Contribution globale nette |
|---|---|---|---|
| E1 | 60 | 86 | + 59 |
| E1b | 44 | 41 | + 36 |
| **Cumul E** | **104** | **127** | **+ 95** |

Audit global IWS : **2114 théorèmes**.

**À réconcilier en E4** : les déclarations privées (exclues des inventaires ciblés), les
constantes engendrées et les différents critères de comptage. **`gEffInf.eq_1`** est recensée
comme matérialisation différée : équation d'une définition de E1, engendrée à la demande dans
`R1Coupled` et attribuée à ce module ; à confirmer en E4.
