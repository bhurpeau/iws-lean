# Annexe G — G10a : étude de faisabilité de l'instanciation scalaire (annexe D)

Date : 3 décembre 2026. Statut : **validé** (message « Validation de la faisabilité G10a et
ouverture du palier 1 »), avec les arbitrages et précisions du § 13. La faisabilité est
**scientifiquement argumentée, mais non certifiée** : l'existence sur tout intervalle fini demeure
l'obligation analytique principale.

Branche : `annexe-g/g10a-faisabilite`, créée depuis `main` = `15587e3`.

Références :
- `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`). Le fichier est
  identique au `HEAD` du dépôt IWS.
  - `annexe-histoires-monoide`, l. 43–80 : alphabet `𝓔 = 𝓔_act ∪ 𝓓` (décision D-06), transitions
    `Φ_e`.
  - `annexe-histoires-observation`, l. 220–300 : lectures terminales et de chemin ; (O1)–(O4),
    dont (O2′) ; lecture binaire du bassin, « l'attracteur de référence étant fixé ».
- Dossier de conception `G0_conception.md`, § 8 (« Instanciation G10a »).
- Rapport de clôture `G11a_cloture.md`, § 6 (obligations d'instanciation).

**Périmètre de cette étude.**
- Aucun module certifié (A, C, D, G, `Core`, `Analysis`, `Vendor`) n'est modifié, et aucun module
  Lean n'est ajouté au dépôt.
- Aucun manuscrit n'est modifié.
- Deux prototypes **jetables**, hors dépôt et hors build, ont servi à vérifier les signatures et
  les raccords (§ 9). Ils n'introduisent aucun axiome et aucun `sorry` dans leur version finale.
- G10b n'est pas abordée, ni aucune réserve de recherche. La convention pré-saut ou post-saut n'est
  pas pertinente ici, car le flot scalaire est continu et sans saut.

---

## 1. Résultats effectivement réutilisables

| Déclaration | Fichier | Énoncé (forme exacte abrégée) | Hypothèses exactes |
|---|---|---|---|
| `ScalarParams` | `AnnexC/ScalarSystem.lean` | structure `⟨lam, γ₀, γ₁, α, β, ζ, c, u⟩`, sans contrainte de signe | — |
| `field p` | idem | `!₂[v, −(γ₀ + γ₁·(c·|θ|))·v − mpar λ (c·θ)·x + ζ·tanh x, α·tanh x + u − β·θ]` sur `ℝ³ = EuclideanSpace ℝ (Fin 3)` | — |
| `mpar lam r` | idem | `(1 + r²)/(1 + (1+λ) r²)` | — |
| `mpar_den_pos` | idem | `0 < 1 + (1+λ) r²` | `0 ≤ lam` |
| `continuous_field`, `exists_lipschitzOnWith_field` | idem | continuité ; caractère lipschitzien sur les compacts | `0 ≤ lam` pour le second |
| `forcedParams lam γ₀ γ₁ α β ζ g w` | `AnnexD/ForcedSystem.lean` | `⟨…, c := √2, u := g * w⟩` | — |
| `locallyLipschitz_field` | idem | `LocallyLipschitz (field p)` | `0 ≤ p.lam` |
| `isIntegralCurveOn_field_of_isTrajectoryOn` | idem | trajectoire `ContinuousSystem` ⇒ `IsIntegralCurveOn` | `hF : ∀ t z, sys.F t z () = field p z` |
| `eqOn_of_isTrajectoryOn_field` | idem | deux trajectoires sur `Icc a b` de même valeur en `a` coïncident | `0 ≤ p.lam`, `hF` |
| `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` | `Analysis/ODEUniqueness.lean` | unicité sur `Icc a b` pour `IsIntegralCurveOn γ (fun _ => v)` | `LocallyLipschitz v`, `[ProperSpace E]` |
| `restTrace`, `restState` | `AnnexD/RestInvariance.lean` | `θ(t) = u/β + (θ₀ − u/β)·e^{−β(t−t₀)}`, `restState = !₂[0, 0, restTrace]` | — |
| `hasDerivAt_restState` | idem | `restState` est une courbe intégrale de `field p` sur `ℝ` | `p.β ≠ 0` |
| `eq_restState_of_isTrajectoryOn`, `isForwardInvariant_rest` | idem | invariance de `{x = 0, v = 0}`, forme explicite du flot sur cette variété | `0 ≤ p.lam`, `p.β ≠ 0` |
| `tendsto_rest` | idem | convergence vers `(0, 0, u/β)` sur `[a, +∞)` depuis le repos | `0 ≤ p.lam`, `0 < p.β` |
| `Protocol`, `abruptProtocol g` | `AnnexD/Appropriation.lean` | `ℝ → ℝ` ; `fun _ => g` | — |
| `protocolField p w P t z` | idem | `field {p with u := P t * w} z` | — |
| `IsExposure p w P T z₀ z₁` | idem | `∃ γ, IsIntegralCurveOn γ (protocolField p w P) (Icc 0 T) ∧ γ 0 = z₀ ∧ γ T = z₁` | — |
| `HasAutonomousOmega p z A` | idem | `∀ γ, IsIntegralCurveOn γ (fun _ => field {p with u := 0}) (Ici 0) → γ 0 = z → omegaLimit atTop (fun t _ => γ t) univ = A` | — |
| `IsAppropriated p w P T z₀ A₀ A₁` | idem | `HasAutonomousOmega p z₀ A₀ ∧ A₁ ≠ A₀ ∧ ∃ z₁, IsExposure p w P T z₀ z₁ ∧ HasAutonomousOmega p z₁ A₁` | — |
| `IsPicardLindelof`, `exists_eq_forall_mem_Icc_hasDerivWithinAt(₀)` | Mathlib `Analysis/ODE/{PicardLindelof,ExistUnique}` | existence sur `Icc tmin tmax` | lipschitzien et borné sur une boule ; `L·max(…) ≤ a − r` |
| `norm_le_gronwallBound_of_norm_deriv_right_le` | Mathlib `Analysis/ODE/Gronwall` | inégalité de Grönwall | dérivée à droite sur `[a, b)`, continuité sur `Icc a b` |
| `IsIntegralCurveOn.comp_add` | Mathlib | translation temporelle des courbes intégrales | — |
| `mem_omegaLimit_iff_frequently`, `Filter.map_add_atTop_eq` | Mathlib | caractérisation de `ω` ; invariance de `atTop` par translation | — |
| `ExecModel`, `SplitExec`, `histMap`, `histMap_mul_apply`, `terminalResponse`, `pathResponse`, réponse ancrée | `AnnexG/*` (certifiés) | interfaces cibles (§ 2) | — |

**Constats négatifs.**
- Aucun résultat d'**existence** de solutions pour `field p` n'existe dans le projet, ni local, ni
  sur un intervalle, ni global.
- `HasAutonomousOmega` et `IsAppropriated` sont donc, à ce jour, des prédicats dont la
  non-vacuité n'est pas établie hors de la variété de repos : sans trajectoire globale issue de
  `z`, `HasAutonomousOmega p z A` est vrai pour tout `A`.
- `field p` n'est **en général pas** globalement lipschitzien, à cause du produit `γ₁·c·|θ|·v`
  et du coefficient `mpar λ (c·θ)·x`. Pour certains paramètres (par exemple `γ₁·c = 0` et
  `λ = 0`), il l'est.
- L'infrastructure de prolongement du projet ne s'applique pas telle quelle :
  - `Vendor/Caratheodory/Global` vise des solutions de Carathéodory bilatérales ;
  - `Core/Hybrid/GlobalFlow` est propre au réseau hybride.

## 2. Interfaces cibles (G, certifiées, non modifiées)

```lean
structure ExecModel (Φ : E → 𝔛 → 𝔛) (Ex : Type*) where
  Exec : FreeMonoid E → 𝔛 → Ex
  Compat : Ex → Ex → Prop
  concat : (E₀ E₁ : Ex) → Compat E₀ E₁ → Ex
  exec_compat : ∀ H₁ H₂ X, Compat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X))
  exec_mul : ∀ H₁ H₂ X, Exec (H₁ * H₂) X = concat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X)) (exec_compat H₁ H₂ X)

def terminalResponse (Φ : E → 𝔛 → 𝔛) (τ : 𝔛 → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 := τ (histMap Φ H X)
def pathResponse (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 := ω (M.Exec H X)
```

Une instanciation fournit donc `E`, `𝔛`, `Φ`, `Ex`, un `ExecModel` (avec preuves de `exec_compat`
et `exec_mul`), puis des lectures `τ` ou `ω`. (O2′) n'est pas une interface de G : c'est une
obligation à énoncer et à démontrer pour chaque lecture terminale concrète, avec son régime
terminal déclaré.

## 3. Choix de modélisation proposés

1. **Domaine.** `𝔛 = ℝ³`, entier.
   - Les paramètres `p : ScalarParams` et la direction `w : ℝ` sont fixés.
   - Aucune restriction de domaine n'est requise pour l'existence en temps fini (§ 4, O5c).
   - La seule hypothèse de paramètre est `0 ≤ p.lam`, portée en **hypothèse des théorèmes**, et non
     dans les définitions.
2. **Alphabet (D-06).** Somme disjointe :
   ```lean
   inductive Episode
     | act (g : ℝ) (T : ℝ≥0)   -- épisode actif d'intensité g et de durée T
     | delay (T : ℝ≥0)         -- délai : générateur d'attente à part entière
   ```
   - Champ associé : `{p with u := g * w}` pour `act g T`, et `{p with u := 0}` pour `delay T`.
   - Ainsi, `delay T` et `act 0 T` sont deux **lettres distinctes**, de même transition. Leur
     égalité `Φ (delay T) = Φ (act 0 T)` sera un théorème, et non une identification par
     construction.
   - Ce choix respecte « un délai est une opération du protocole à part entière » (l. 54–56).
3. **Transitions.** `Φ e z = γ T`, où `γ` est **la** solution sur `Icc 0 T` du champ de `e` issue
   de `z`. La définition utilise `Classical.choose`, et l'unicité (`Phi_eq`) rend la valeur
   indépendante du témoin choisi.
4. **Exécutions.** `Ex = ℝ³ × List Seg × ℝ³` (état initial, segments, état final).
   - Chaque segment `Seg = Episode × ℝ³ × (ℝ → ℝ³)` porte l'épisode, l'état initial et le chemin
     **canonique** `t ↦ γ (projIcc 0 T t)`. Ce chemin est indépendant du choix par unicité et
     constant hors de `[0, T]`.
   - `Compat a b :≡ (état final de a) = (état initial de b)`.
   - `concat` concatène les listes.
   - Cette variante donne à la compatibilité un contenu effectif : le raccord chronologique. La
     variante plus simple `Compat := True` est également vérifiée (§ 9).

## 4. Tableau des obligations

Légende des statuts : **établi** (déclaration existante, utilisable telle quelle) ; **dérivable**
(démonstration identifiée à partir de l'existant, à écrire) ; **conditionnel** (dérivable sous
une hypothèse elle-même non encore établie) ; **manquant** (rien d'existant ; travail propre) ;
**indéterminé** (dépend d'un arbitrage ou hors du modèle).

| # | Obligation | Signature cible | Existant | Hypothèses exactes | Lemmes intermédiaires | Statut |
|---|---|---|---|---|---|---|
| O1 | Domaine des réalisations | `𝔛 := ℝ³`, `p`, `w` fixés | `ScalarParams`, `field` | `0 ≤ p.lam` (théorèmes) | — | **établi** |
| O2 | Alphabet actifs et délais | `inductive Episode` (§ 3.2) | — | aucune | `epParams : Episode → ScalarParams` | **manquant** (définition élémentaire) |
| O3 | Conditions sur amplitudes et durées | `g : ℝ` quelconque, `T : ℝ≥0` | — | aucune sur `g` ; `T ≥ 0` par typage | `Φ (act g 0) = id` | **dérivable** |
| O4 | Transformations élémentaires | `Phi : Episode → ℝ³ → ℝ³` | prototype `Phi`, `Phi_eq` | `0 ≤ p.lam` | O5c | **conditionnel** à O5c ; **dérivable** une fois O5c prouvé |
| O5a | Unicité sous forçage constant, sur `Icc a b` | `EqOn γ₁ γ₂ (Icc a b)` | `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` + `locallyLipschitz_field` | `0 ≤ p.lam`, même valeur initiale | aucun (prototype `solves_unique`) | **établi** |
| O5b | Existence **locale** | `∃ ε > 0, ∃ γ, …(Icc 0 ε)` | `IsPicardLindelof`, `exists_lipschitzOnWith_field`, `continuous_field` | `0 ≤ p.lam` | borne de `field` sur une boule | **dérivable** (inutile si O5c est prouvé par troncature) |
| O5c | Existence sur **l'intervalle déclaré** `[0, T]`, depuis tout état | `∀ e z, ∃ γ, IsIntegralCurveOn γ (fun _ => field (epParams p w e)) (Icc 0 T) ∧ γ 0 = z` | prototype `exists_integralCurve_of_lipschitz_bounded` (champ globalement lipschitzien et borné) | `0 ≤ p.lam` ; aucune hypothèse de signe sur `γ₀, γ₁, α, β, ζ` | (i) borne a priori par Grönwall ; (ii) troncature lipschitzienne ; (iii) argument de première sortie | **manquant**, **dérivable** |
| O5d | Existence **globale** sur `Ici 0` | `∃ γ, IsIntegralCurveOn γ (fun _ => field q) (Ici 0) ∧ γ 0 = z` | — | `0 ≤ q.lam` | O5c pour tout `n` + O5a + recollement | **manquant**, **dérivable** de O5c ; **jamais** de O5a seul |
| O6 | Redémarrage depuis un état atteint (cocycle) | `Phi (act g (s+t)) = Phi (act g t) ∘ Phi (act g s)` ; restriction `γ(· + s)` | `IsIntegralCurveOn.comp_add`, O5a | `0 ≤ p.lam` | recollement de deux courbes intégrales en une jonction (`HasDerivWithinAt.union`) | **dérivable** |
| O7 | Représentation des exécutions | `Ex := ℝ³ × List Seg × ℝ³` | prototypes `endpointModel`, `listModel` | aucune | `segs_append` | **dérivable** (prototype vérifié) |
| O8 | `exec_compat`, `exec_mul` | champs de `ExecModel` | prototypes | **aucune** au-delà de « `Φ` est une fonction » ; ni translation temporelle ni redémarrage | `histMap_mul_apply`, `FreeMonoid.toList_mul` | **dérivable** (prototype vérifié : `rfl` et `simp`) |
| O9a | Lectures terminales d'état `τ : ℝ³ → 𝒴` | `terminalResponse Phi τ` | interface G | O4 | — | **dérivable** dès O4 |
| O9b | Lecture du bassin, attracteur de référence `A` fixé | `basin A z := HasAutonomousOmega p z A` (`𝒴 = Prop`) | `HasAutonomousOmega` | aucune pour la **définition** | — | **établi** (définition) ; non-vacuité **conditionnelle** à O5d |
| O9c | Lecture à valeur ω-limite | `omegaLimit` de **la** trajectoire globale | `omegaLimit` | O5d, O5a | — | **conditionnel** à O5d |
| O9d | Lectures de chemin (nombre de Kairos de la sonde, calendrier) | `ω : Ex → 𝒴` | — | — | — | **indéterminé** : le modèle scalaire D n'a pas de sonde de Kairos |
| O10a | (O2′) pour la lecture du bassin | `basin A (Phi (delay T) z) ↔ basin A z`, pour **tout** `z` | prototype `omegaLimit_comp_add` | `0 ≤ p.lam` | O5a, O6 (translation et recollement), invariance de `ω` par égalité à terme, identification `{p with u := 0 * w} = {p with u := 0}` | **dérivable**, **sans** O5d (§ 6) |
| O10b | (O2′) pour une lecture d'état, régime = équilibres autonomes | `field {p with u := 0} z = 0 → τ (Phi (delay T) z) = τ z` | O5a | `0 ≤ p.lam` | solution constante | **dérivable** |
| O10c | Échec de (O2′) pour une lecture d'état générale | `¬ ∀ z T, τ (Phi (delay T) z) = τ z` pour `τ z = z 2` | `restState`, prototype `Phi_rest` | `p.β ≠ 0` (exemple `β = 1`, `z = (0, 0, 1)`, `u = 0`) | `restTrace` explicite | **dérivable** (contre-exemple) |
| O11 | Raccord avec l'exposition D | `IsExposure p w (abruptProtocol g) T z (Phi (act g T) z)` | prototype `isExposure_Phi` | aucune | — | **dérivable** (prototype vérifié) |
| O12 | Raccord avec l'appropriation D | `IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔ basin A₀ z ∧ A₁ ≠ A₀ ∧ basin A₁ (Phi (act g T) z)`, à protocole `(g, T)`, état initial `z` et référence `A₀` **fixés** ; la condition sur le bassin de départ est conservée | `IsAppropriated`, O5a | `0 ≤ p.lam` | `Phi_eq` (toute exposition aboutit à `Phi`) | **dérivable** ; aucun verdict effectif n'est affirmé |
| O13 | Variété de repos, flot explicite | `Phi e !₂[0, 0, θ] = !₂[0, 0, restTrace (epParams p w e) θ 0 T]` | `hasDerivAt_restState`, prototype `Phi_rest` | `0 ≤ p.lam`, `p.β ≠ 0` | — | **dérivable** (prototype vérifié) ; existence **établie sans O5c** sur cette variété |

## 5. Distinctions préservées

1. **Local, intervalle déclaré, global.** Trois énoncés distincts : O5b, O5c et O5d.
   - Seul O5c est requis pour définir `Φ` et `Exec` : les épisodes ont une durée finie.
   - O5d n'intervient que pour la **non-vacuité** des lectures asymptotiques (O9b, O9c, O12).
2. **Unicité et existence.**
   - L'unicité (O5a) est établie.
   - L'existence globale **n'en est pas déduite** : O5d repose sur O5c (borne a priori sur tout
     horizon fini), puis seulement sur O5a pour recoller.
   - Sans O5c, l'unicité ne donne rien sur l'existence.
3. **État terminal en temps fini et comportement asymptotique.**
   - `Φ_𝓗(X)` est l'état atteint au temps fini `ΣT` : lectures O9a.
   - Le bassin est une propriété asymptotique de la relaxation autonome **issue** de cet état :
     lectures O9b et O9c.
   - Le manuscrit qualifie de terminale la lecture binaire « repos ou appropriation, l'attracteur
     de référence étant fixé » (l. 293–296). La formalisation la réalise comme une fonction de
     l'état terminal (`basin A ∘ Φ_𝓗`), dont la valeur est asymptotique. Les deux niveaux ne sont
     pas confondus.
4. **Lecture définie et lecture non vide.**
   - `basin A` est définie sans existence globale.
   - Sans trajectoire globale issue de `z`, elle est vraie pour tout `A` : c'est une vacuité, et
     non une information. O5d l'exclut.
   - Quatre propriétés distinctes (§ 13.5) : existence globale d'une trajectoire ; élimination de
     la vérité par vacuité de `HasAutonomousOmega` ; non-vacuité de l'ensemble ω-limite ;
     qualification de cet ensemble comme attracteur. L'existence globale ne garantit pas les deux
     dernières (sur la variété de repos avec `β < 0`, la trace diverge et l'ensemble ω-limite est
     vide).

## 6. (O2′) : analyse

**Énoncé du manuscrit (l. 278–279).** « Toute lecture terminale est invariante par prolongation
admissible de la relaxation après l'atteinte du régime terminal déclaré. »

**Traduction proposée.** Pour une lecture terminale `τ` et un régime terminal déclaré
`𝒯 ⊆ ℝ³` :
```
∀ z ∈ 𝒯, ∀ T, τ (Phi (delay T) z) = τ z.
```
La « relaxation » est le délai, c'est-à-dire le forçage nul. La prolongation « admissible » est
l'ajout d'une lettre `delay T`.

**Lecture du bassin (O10a), avec `𝒯 = ℝ³`.** Démonstration identifiée, dans les deux sens.
- **(⇐)** Si `γ` est une trajectoire globale autonome issue de `z`, alors :
  - `γ(· + T)` est une trajectoire globale issue de `γ T` ;
  - `γ T = Phi (delay T) z`, par O5a sur `[0, T]` ;
  - `ω(γ(· + T)) = ω(γ)` par `omegaLimit_comp_add` (vérifié en prototype).
- **(⇒)** Si `η` est une trajectoire globale issue de `Phi (delay T) z`, on recolle le chemin de
  l'épisode sur `[0, T]` et `η(· − T)`. On obtient une trajectoire globale issue de `z` (O6, jonction
  en `T`), et ses ω-limites coïncident avec celles de `η`, par translation et égalité à terme.
- **Portée.** Ni l'un ni l'autre sens n'utilise O5d. Si aucune trajectoire globale n'existe, les
  deux membres sont vrais par vacuité. (O2′) est donc démontrable inconditionnellement, mais elle
  n'est **informative** que sous O5d.
- **Identification technique.** Le champ du délai est `{p with u := 0}` par construction (§ 3.2) ;
  c'est exactement le champ de `HasAutonomousOmega`. Pour `act 0 T`, il faut l'égalité
  propositionnelle `0 * w = 0`.

**Lectures d'état.**
- (O2′) est **fausse en général** (O10c).
- Elle est vraie si le régime déclaré est l'ensemble des équilibres autonomes (O10b).
- Une lecture d'état ne peut donc pas recevoir (O2′) sans déclarer un régime restreint. Ce régime
  doit être déclaré explicitement avec la lecture, et non introduit silencieusement.

## 7. Difficultés

### Mathématiques

1. **Existence sur `[0, T]` (O5c), le cœur du travail.** Le champ n'est **en général**
   pas globalement lipschitzien. Borne a priori proposée, valable **sans** hypothèse de signe sur
   `γ₀, γ₁, α, β, ζ` :
   - `|θ̇| ≤ |α| + |u| + |β|·|θ|`, d'où par Grönwall `|θ(t)| ≤ Θ(T)` sur `[0, T]` ;
   - puis, pour `y = (x, v)` : `‖ẏ‖ ≤ (2 + |γ₀| + |γ₁|·|c|·Θ(T))·‖y‖ + |ζ|`, en utilisant
     `0 < mpar ≤ 1` pour `λ ≥ 0` et `|tanh| ≤ 1`, d'où une borne par Grönwall.

   L'existence suit par troncature :
   - un champ `field ∘ ρ_R`, avec `ρ_R` le rabot coordonnée par coordonnée, est globalement
     lipschitzien et borné ; le prototype B montre l'existence sur `[0, T]` dans ce cas ;
   - un argument de première sortie montre ensuite que la solution tronquée reste dans la région
     où `ρ_R = id` si `R` dépasse la borne a priori.

   Cette démonstration n'est pas dans le manuscrit, qui suppose implicitement l'exécutabilité.
   C'est une **insuffisance de démonstration** du côté concret, et non une erreur. Elle est
   comblable sans hypothèse supplémentaire.
2. **Non-vacuité du bassin.**
   - O5d est dérivable de O5c.
   - Hors de la variété de repos, on ne sait **rien** de l'attracteur atteint : aucun résultat D ne
     décrit les ω-limites hors de `{x = v = 0}`.
   - Une lecture du bassin est donc **définie et invariante (O2′)**, mais sa valeur n'est
     calculable que sur la variété de repos (O13 avec `tendsto_rest`, `β > 0`).
   - Exhiber deux histoires séparées par cette lecture hors du repos relève de l'analyse de D, et
     non de G10a.
3. **Régime terminal déclaré.** Le manuscrit ne précise pas `𝒯` pour chaque lecture. La
   proposition est la suivante :
   - `𝒯 = ℝ³` pour le bassin ;
   - les équilibres autonomes pour une lecture d'état.
   - **À valider.**
4. **Alphabet (D-06).** Il faut décider si un épisode actif d'intensité nulle est admis. La
   proposition l'admet, comme lettre distincte du délai et de même transition. L'exclure
   (`g ≠ 0`) serait une restriction de domaine, à déclarer explicitement si elle est retenue.

### Techniques

- `IsIntegralCurveOn` sur `Icc` donne des dérivées **intérieures à `Icc`**, alors que Grönwall
  demande des dérivées à droite sur `[a, b)`. Le passage est un lemme de voisinage à écrire.
- Recollement de deux courbes intégrales en une jonction (O6, O10a). Il faut obtenir
  `HasDerivWithinAt` sur l'union des deux intervalles, ou `HasDerivAt` à l'intérieur, à partir des
  deux demi-dérivées.
- Le caractère 1-lipschitzien du rabot coordonnée par coordonnée sur `EuclideanSpace ℝ (Fin 3)`
  doit être démontré (somme des carrés).
- `Classical.choose` dans `Phi` et `path` : la dépendance à `Classical.choice` est attendue, et
  l'indépendance du témoin est démontrée (`Phi_eq`).
- Égalités de structures `{p with u := …}`, comme `0 * w = 0` : `simp` suffit.
- Audit : `scripts/AuditAnnexG.lean` ne couvre que les dix modules abstraits. Un script distinct est
  à prévoir pour l'instance, afin de ne pas modifier l'audit certifié.

## 8. Hypothèses manquantes et restrictions de domaine

| Élément | Nature | Traitement proposé |
|---|---|---|
| `0 ≤ p.lam` | hypothèse de paramètre, déjà requise par D | hypothèse **explicite** des théorèmes (unicité, existence, (O2′)) ; jamais dans les définitions |
| `p.β ≠ 0`, `0 < p.β` | uniquement pour O13 et le calcul du bassin sur le repos | hypothèse locale des théorèmes concernés |
| `T ≥ 0` | durée | par typage (`ℝ≥0`) ; ce n'est pas une restriction, car une durée négative n'est pas un épisode |
| Restriction de `𝔛` | **aucune** requise | `𝔛 = ℝ³` entier ; la variété de repos est un **sous-cas** calculable, non une restriction |
| Existence (O5c) | lacune de démonstration, non d'hypothèse | à **démontrer** ; jamais posée comme axiome ; transitoirement, paramètre explicite `ExistenceHyp p w` dans les prototypes |
| Hypothèses de signe sur `γ₀, γ₁, α, β, ζ` | **non requises** pour l'existence en temps fini | aucune |

Aucune hypothèse manquante n'apparaît dans les énoncés de G. Toutes les obligations portent sur le
côté concret.

## 9. Prototypes jetables (hors dépôt, hors build)

Les fichiers se trouvent dans le répertoire temporaire de session :
- `G10aProto.lean`
- `G10aProto2.lean`

Compilation par `lake env lean`, sur la toolchain du projet. Le dépôt n'est pas modifié
(`git status` propre).

| Déclaration prototype | Ce qui est vérifié | Axiomes |
|---|---|---|
| `listModel` (`Compat := True`, `concat := ++`) | `exec_compat`, `exec_mul` pour tout `Φ` et tout `seg` | `propext, Quot.sound` |
| `endpointModel` (`Compat :=` égalité des états de raccord) | idem, avec raccord effectif (`rfl`) | `propext, Quot.sound` |
| `exists_integralCurve_of_lipschitz_bounded` | existence sur `[0, T]` pour un champ globalement lipschitzien et borné, via `IsPicardLindelof` | `propext, Classical.choice, Quot.sound` |
| `Phi`, `solves_unique`, `Phi_eq` | transition sous `ExistenceHyp p w` ; indépendance du témoin ; signature de `locallyLipschitz_field (epParams p w e) hlam` | idem |
| `model` | `ExecModel (Phi hex) (List (Episode × ℝ³ × (ℝ → ℝ³)))` | idem |
| `isExposure_Phi` | raccord O11 **par `rfl`** sur `protocolField` / `abruptProtocol` | idem |
| `solves_rest`, `Phi_rest` | O13 : flot explicite sur le repos | idem |
| `omegaLimit_comp_add` | invariance de `ω` par translation temporelle (ingrédient de O10a) | idem |

**Réserves.**
- Dans les prototypes, l'existence est un **paramètre explicite** (`hex : ExistenceHyp p w`) : ce
  n'est ni un axiome ni un `sorry`.
- L'alphabet prototype est `⟨g, T, 0 ≤ T⟩` (sans distinction act/délai). La somme disjointe du
  § 3.2 n'a pas été prototypée ; elle ne pose pas de difficulté de typage.
- Les prototypes ne seront pas versés au dépôt.

## 10. Proposition de périmètre minimal d'instanciation

Branche dédiée à créer après validation, et modules nouveaux uniquement :
- le lemme analytique générique dans `IWS/Analysis/` ;
- les modules d'instance dans `IWS/AnnexG/ScalarInstance/` ;
- l'ajout des imports dans `IWS.lean`.

**Palier 1 (indispensable) : modèle d'exécution inconditionnel.**
- `Analysis` : existence sur `[0, T]` pour un champ globalement lipschitzien et borné ; Grönwall
  scalaire et vectoriel adapté à `IsIntegralCurveOn` sur `Icc`.
- Borne a priori pour `field p` et existence O5c, sous `0 ≤ p.lam`.
- `Episode` (act / délai), `epParams`, `Phi`, `Phi_eq`, `Phi (delay T) = Phi (act 0 T)`,
  `Phi _ 0 = id`.
- `ExecModel` à raccord effectif (§ 3.4), chemins canoniques.
- Raccord O11 (`IsExposure`).

**Palier 2 : lecture du bassin et (O2′).**
- O6 (redémarrage, recollement), O10a ((O2′) du bassin), O10b, O10c.
- O5d (existence globale), pour la non-vacuité.
- O12 (appropriation comme lecture terminale à attracteur de référence fixé).

**Palier 3 (optionnel, recommandé pour un exemple concret).**
- O13 et le calcul du bassin sur la variété de repos (`β > 0`) : `basin {(0, 0, 0)}` vrai depuis
  tout état de repos, pour l'histoire vide et après tout délai.

**Hors périmètre.**
- G10b ; lectures de chemin de type Kairos (O9d) ; (O4) ; description des attracteurs hors du repos.
- Toute affirmation qu'une appropriation se produit effectivement.
- Toute modification de D, de G ou du manuscrit.

**Ordre de grandeur (estimation, non engagement).**
- Palier 1 : de l'ordre de 400 à 700 lignes, dont l'essentiel pour O5c.
- Palier 2 : 300 à 500 lignes.
- Palier 3 : moins de 150 lignes.

## 11. Conclusion argumentée

L'instanciation scalaire est **faisable sans axiome concret, sans restriction de domaine et sans
modification des modules certifiés**.

1. **Interface G.** Les obligations propres à `ExecModel` (`exec_compat`, `exec_mul`) ne posent
   **aucune** difficulté, sous la représentation par segments en temps local : ni translation
   temporelle, ni redémarrage, ni convention aux frontières n'y interviennent. Les prototypes l'ont
   vérifié.
2. **Unicité.** Elle est établie et suffit à rendre `Φ` et les chemins indépendants des choix.
3. **Obstacle réel.** C'est l'**existence sur un intervalle déclaré** (O5c), absente du projet et
   du manuscrit.
   - Elle est dérivable sous la seule hypothèse `0 ≤ λ`, déjà requise par D, par une borne a priori
     en deux temps (θ, puis `(x, v)`) et une troncature.
   - Le pas technique de la troncature a été vérifié en prototype.
   - Tant qu'O5c n'est pas démontrée, toute instanciation reste **conditionnelle**. Elle ne doit
     pas être présentée comme certifiée.
4. **(O2′).** Elle est démontrable pour la lecture du bassin à attracteur de référence fixé, et
   pour tout état, indépendamment de l'existence globale. Elle n'est informative qu'avec O5d. Elle
   est **fausse** pour les lectures d'état en général : le régime terminal doit être déclaré avec
   chaque lecture.
5. **Limite scientifique.** Hors de la variété de repos, la valeur de la lecture du bassin n'est
   pas calculable avec les résultats actuels de D. L'instanciation certifierait le **cadre**
   (modèle, lectures, (O2′)), et non des verdicts d'appropriation concrets.

**Recommandation.** Engager G10a sur les paliers 1 et 2, avec le palier 3 comme exemple calculable.
G11b reste conditionnelle à l'achèvement du palier 1 au moins.

## 12. Points soumis à arbitrage (tranchés au § 13)

1. Alphabet : somme disjointe act / délai, avec actifs d'intensité nulle **admis** (§ 3.2,
   § 7.4).
2. Représentation des exécutions : variante à raccord effectif (recommandée) ou
   `Compat := True`.
3. Régimes terminaux déclarés : `ℝ³` pour le bassin, équilibres autonomes pour les lectures
   d'état (§ 6).
4. Lecture du bassin à valeurs dans `Prop` (`HasAutonomousOmega`), ou version à valeur ω-limite
   (O9c, conditionnelle à O5d).
5. Emplacement des modules : `IWS/Analysis/` (générique) et `IWS/AnnexG/ScalarInstance/`, script
   d'audit distinct, tag `annex-g-instance-d-…`.
6. Périmètre : paliers 1 et 2, palier 3 optionnel.
7. Commit de ce dossier sur `annexe-g/g10a-faisabilite`, après validation, comme pour les phases
   précédentes.

## 13. Arbitrages et précisions de validation

1. **Existence.** Stratégie retenue :
   - contrôle a priori de θ, puis de la dynamique `(x, v)`, sur tout horizon fini ;
   - troncature lipschitzienne et bornée ;
   - argument de première sortie, ou tout argument équivalent **sans circularité** dans
     l'application des bornes a priori à la solution tronquée.

   Généralité préservée : tous les paramètres, domaine `ℝ³` entier, hypothèse explicite `0 ≤ λ`.
   Existence locale, sur un intervalle déclaré et globale restent distinguées. Le cas `T = 0` est
   traité explicitement. Aucune hypothèse d'existence non démontrée ne subsiste dans
   l'instanciation définitive.
2. **Alphabet.** Somme disjointe `act` / `delay`.
   - Les épisodes actifs d'intensité nulle et les durées nulles sont admis.
   - À démontrer : `Φ (act 0 T) = Φ (delay T)` et l'identité des transitions de durée nulle.
   - Ces lettres ne sont identifiées ni entre elles ni à l'histoire vide. Les histoires ne sont pas
     normalisées par suppression des épisodes de durée nulle.
3. **Exécutions.** Variante à raccord effectif des états.
   - Les chemins locaux canoniques sont indépendants du choix de solution. Leur prolongement
     constant hors de l'intervalle déclaré est une **convention de représentation**.
   - Trois notions restent distinctes : concaténation de listes, continuité au raccord, recollement
     analytique de courbes intégrales.
   - Aucune dérivabilité n'est imposée aux frontières entre épisodes de forçages différents.
   - Cocycle sous forçage constant : examiner d'abord la preuve par restriction, translation et
     unicité. Le lemme de recollement analytique est réservé aux résultats qui le nécessitent.
4. **Lecture du bassin.** Lecture propositionnelle `HasAutonomousOmega` à ensemble de référence
   fixé ; la lecture à valeur ensemble ω-limite est reportée.
5. **Distinctions asymptotiques.** Existence globale d'une trajectoire ; élimination de la vacuité ;
   non-vacuité de l'ensemble ω-limite ; qualification comme attracteur. L'existence globale ne
   garantit pas les deux dernières. Le témoin divergent (variété de repos, `β < 0`) n'est pas
   formalisé.
6. **Régimes de (O2′).** `ℝ³` pour le bassin. Les équilibres autonomes sont un régime
   **suffisant** pour les lectures d'état arbitraires ; il n'est présenté ni comme nécessaire ni
   comme maximal.
7. **Appropriation.** La condition sur le bassin de départ et la référence `A₀` est conservée. Le
   verdict d'appropriation n'est une lecture terminale qu'à protocole, état initial et référence
   fixés. Aucun verdict effectif n'est affirmé hors des résultats disponibles.
8. **Organisation.**
   - Modules nouveaux dans `IWS/Analysis/` et `IWS/AnnexG/ScalarInstance/`.
   - Audit distinct, couvrant les lemmes analytiques nouveaux et les modules d'instance.
   - Audit et tag abstraits préservés ; tag historique de D conservé ; aucun module certifié
     modifié.
   - Nom provisoire du futur tag : `annex-g-scalar-instance-certified-v4.36.0`.
9. **Palier 1.** Deux jalons de validation :
   - **P1a** : existence sur tout intervalle fini (lemmes génériques et bornes propres au champ
     scalaire) ;
   - **P1b** : alphabet, transitions, chemins canoniques, `ExecModel` à raccord effectif, raccord
     avec `IsExposure`.

   P1a est soumis à validation avant P1b. Le palier 2 est validé en principe, sous réserve de la
   validation complète du palier 1. Le palier 3 reste optionnel.
10. **Périmètre.** Ni manuscrit modifié, ni G10b, ni réserves de recherche. Aucun tag définitif ni
    fusion dans `main` avant validation de G11b. Toute difficulté mathématique non anticipée est
    documentée et soumise à arbitrage, sans restriction silencieuse du domaine.
11. **Validation de P1a** (message « Validation de P1a et ouverture de P1b »).
    - L'argument de première sortie est **remplacé** par la borne a priori uniforme pour les
      champs composés `field p ∘ ρ`, sous contraction coordonnée par coordonnée en valeur absolue
      (`|ρ z i| ≤ |z i|`). La borne est indépendante du rayon de troncature.
    - C'est un **choix de démonstration validé**, couvert par la mention « ou tout argument
      équivalent sans circularité » du point 1, qui est conservée. Ce n'est pas une extension du
      périmètre scientifique.
    - L'unicité est énoncée sur l'intervalle déclaré (`EqOn … (Icc a b)`) ; aucune égalité des
      prolongements hors de cet intervalle n'est inférée. L'existence sur tout horizon fini reste
      distincte de la construction d'une trajectoire globale unique (palier 2). Aucune hypothèse de
      convergence ni de stabilité asymptotique n'est faite.
    - Pour G11b : comparer les **inventaires normalisés** de l'audit abstrait, et pas seulement
      leurs totaux.
