import IWS.AnnexG.Histories

/-!
# Annexe G, G2 : exécutions et axiome de concaténation

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-observation`, `eq:annexe-G-concatenation-executions`. Dossier de
conception : `docs/AnnexG/G0_conception.md`, § 2 (G2) et § 3.

## Contenu

* `ExecModel Φ Ex` : modèle d'exécution au-dessus des transitions `Φ`. `Exec_𝓗(X)` est
  l'exécution complète issue de `X` (un élément d'un type `Ex` de segments), la concaténation
  chronologique `⌢` n'est définie que sur les paires de segments **compatibles**, et l'axiome de
  concaténation (`eq:annexe-G-concatenation-executions`) est un champ de la structure.
* `SplitExec M` : exécution **découpée**, c'est-à-dire une paire de segments compatibles
  (segment initial, segment terminal). `M.split X 𝓗₀ 𝓗` est le découpage de l'exécution de
  `𝓗₀ · 𝓗` selon la **coupe d'histoire déclarée** `(𝓗₀, 𝓗)`.
* Lemmes dérivés (jamais postulés) : raccord du découpage (`concat_split`), absorption par
  l'exécution de l'histoire vide sur les segments réalisés (`exec_eq_concat_one_left`,
  `exec_eq_concat_one_right`), associativité sur les segments réalisés (`concat_exec_assoc`),
  même exécution concaténée pour deux coupes d'un même mot (`concat_split_eq_of_mul_eq`).

## Distinctions préservées

* **Histoire, transformation, exécution.** L'histoire est un mot ; `Φ_𝓗 = histMap Φ 𝓗` est la
  transformation de réalisation ; `Exec_𝓗(X)` est l'exécution complète. L'exécution n'est pas
  déduite de la seule transformation terminale : `Ex` ne porte aucune application vers `𝔛`, et
  `exec_not_determined_by_histMap` exhibe deux histoires de même transformation et d'exécutions
  différentes.
* **Coupe déclarée et découpe reconstructible.** Une `SplitExec` mémorise la coupe. Le résultat
  `Exec_{𝓗₀·𝓗}(X)` de la concaténation ne dépend que du mot (`concat_split_eq_of_mul_eq`) : il ne
  détermine donc pas, **en général**, la coupe dont il provient. Cela n'affirme pas que toute
  concaténation détruit la coupe : dans certaines instanciations (par exemple si `Ex` enregistre
  les instants de frontière d'épisode), la coupe peut être reconstructible. Cette
  reconstructibilité n'est **ni postulée ni exclue** abstraitement.

## Ce qui n'est pas supposé

* Aucune structure algébrique sur `Ex` : ni monoïde, ni associativité ni unité de `concat` en
  dehors des segments réalisés et compatibles. `concat` est partielle (elle exige une preuve de
  compatibilité).
* **Aucun élément neutre universel.** Les lemmes d'absorption portent sur `Exec_ε(X)` et
  `Exec_ε(Φ_𝓗(X))`, segments réalisés et compatibles avec leurs voisins ; ils n'affirment pas que
  `Exec_ε(X)` est neutre pour d'autres segments, ni qu'il est indépendant de la réalisation
  initiale `X`.
* Aucune propriété de `Φ` (injectivité, inversibilité, …).
* **Obligations d'instanciation.** `exec_compat` et `exec_mul` sont des champs : toute
  instanciation concrète devra les démontrer (redémarrage, translation temporelle, convention aux
  frontières d'épisodes), sans axiome. La convention pré-saut ou post-saut n'est pas arbitrée.
* **O1** (exécution déterminée) est une garantie de la construction abstraite : `Exec` est une
  fonction. Cela donne le déterminisme de **chaque** réalisation dans le modèle abstrait, et non
  l'identité des exécutions de deux réalisations ou présentations distinctes (signalement
  R-G0-17, non résolu ici). Ce n'est pas une preuve d'existence ni d'unicité des exécutions d'un
  modèle concret : ces propriétés seront à établir pour construire `Exec` lors d'une
  instanciation.
-/

namespace IWS.AnnexG

variable {E 𝔛 Ex : Type*}

/-- **Modèle d'exécution** au-dessus des transitions `Φ` (section `annexe-histoires-observation`).
`Ex` est le type des segments d'exécution ; aucune structure algébrique n'est postulée sur `Ex`. -/
structure ExecModel (Φ : E → 𝔛 → 𝔛) (Ex : Type*) where
  /-- `Exec_𝓗(X)` : exécution complète issue de `X`, déterminée par `X` et `𝓗` (O1). -/
  Exec : FreeMonoid E → 𝔛 → Ex
  /-- Compatibilité de deux segments consécutifs (raccord chronologique). -/
  Compat : Ex → Ex → Prop
  /-- `⌢` : concaténation chronologique, définie seulement sur les paires compatibles. -/
  concat : (E₀ E₁ : Ex) → Compat E₀ E₁ → Ex
  /-- Les segments réalisés successifs sont compatibles : l'exécution de `𝓗₂` depuis l'état
  atteint après `𝓗₁` se raccorde à l'exécution de `𝓗₁`. -/
  exec_compat : ∀ (H₁ H₂ : FreeMonoid E) (X : 𝔛),
    Compat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X))
  /-- **`eq:annexe-G-concatenation-executions`** :
  `Exec_{𝓗₁·𝓗₂}(X) = Exec_{𝓗₁}(X) ⌢ Exec_{𝓗₂}(Φ_{𝓗₁}(X))`. -/
  exec_mul : ∀ (H₁ H₂ : FreeMonoid E) (X : 𝔛),
    Exec (H₁ * H₂) X = concat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X)) (exec_compat H₁ H₂ X)

variable {Φ : E → 𝔛 → 𝔛}

/-- **Exécution découpée** : un segment initial et un segment terminal compatibles. C'est l'objet
que lit une lecture ancrée ; il porte la coupe déclarée, que l'exécution concaténée ne
détermine pas en général. -/
structure SplitExec (M : ExecModel Φ Ex) where
  /-- Segment initial `E₀`. -/
  init : Ex
  /-- Segment terminal `E`. -/
  term : Ex
  /-- Les deux segments sont compatibles. -/
  compat : M.Compat init term

namespace ExecModel

variable (M : ExecModel Φ Ex)

/-- Découpage de l'exécution de `𝓗₀ · 𝓗` issue de `X` selon la **coupe déclarée** `(𝓗₀, 𝓗)` :
segment initial `Exec_{𝓗₀}(X)`, segment terminal `Exec_𝓗(Φ_{𝓗₀}(X))`. -/
def split (X : 𝔛) (H₀ H : FreeMonoid E) : SplitExec M :=
  ⟨M.Exec H₀ X, M.Exec H (histMap Φ H₀ X), M.exec_compat H₀ H X⟩

@[simp] theorem split_init (X : 𝔛) (H₀ H : FreeMonoid E) :
    (M.split X H₀ H).init = M.Exec H₀ X := rfl

@[simp] theorem split_term (X : 𝔛) (H₀ H : FreeMonoid E) :
    (M.split X H₀ H).term = M.Exec H (histMap Φ H₀ X) := rfl

/-- La concaténation d'un découpage redonne l'exécution du mot `𝓗₀ · 𝓗`. C'est le seul point
où intervient l'axiome de concaténation dans le lien entre coupe et exécution composée. -/
theorem concat_split (X : 𝔛) (H₀ H : FreeMonoid E) :
    M.concat (M.split X H₀ H).init (M.split X H₀ H).term (M.split X H₀ H).compat
      = M.Exec (H₀ * H) X :=
  (M.exec_mul H₀ H X).symm

/-- **Même exécution concaténée pour deux coupes d'un même mot.** Si `𝓗₀ · 𝓗 = 𝓗₀' · 𝓗'`, les
deux découpages se recollent en la même exécution `Exec_{𝓗₀·𝓗}(X)`, alors qu'ils peuvent
différer. Une lecture qui ne verrait que l'exécution concaténée ne distingue donc pas ces
coupes **par la seule concaténation**.

Portée : ce lemme n'affirme pas que la coupe est irrécupérable dans tout modèle ; dans certaines
instanciations, elle peut se lire sur le segment concaténé lui-même. La reconstructibilité n'est
simplement pas postulée. -/
theorem concat_split_eq_of_mul_eq (X : 𝔛) {H₀ H H₀' H' : FreeMonoid E}
    (h : H₀ * H = H₀' * H') :
    M.concat (M.split X H₀ H).init (M.split X H₀ H).term (M.split X H₀ H).compat
      = M.concat (M.split X H₀' H').init (M.split X H₀' H').term (M.split X H₀' H').compat := by
  rw [concat_split, concat_split, h]

/-- Absorption à gauche **sur les segments réalisés et compatibles** :
`Exec_𝓗(X) = Exec_ε(X) ⌢ Exec_𝓗(X)`. Lemme dérivé de `exec_mul`, et non hypothèse d'unité sur
`Ex` : `Exec_ε(X)` n'est pas affirmé neutre pour d'autres segments, ni indépendant de `X`. -/
theorem exec_eq_concat_one_left (H : FreeMonoid E) (X : 𝔛) :
    M.Exec H X = M.concat (M.Exec 1 X) (M.Exec H X) (M.exec_compat 1 H X) :=
  M.exec_mul 1 H X

/-- Absorption à droite **sur les segments réalisés et compatibles** :
`Exec_𝓗(X) = Exec_𝓗(X) ⌢ Exec_ε(Φ_𝓗(X))`. Lemme dérivé de `exec_mul` ; même portée que
`exec_eq_concat_one_left`. -/
theorem exec_eq_concat_one_right (H : FreeMonoid E) (X : 𝔛) :
    M.Exec H X = M.concat (M.Exec H X) (M.Exec 1 (histMap Φ H X)) (M.exec_compat H 1 X) := by
  have h := M.exec_mul H 1 X
  rwa [mul_one] at h

/-- Associativité **sur les segments réalisés et compatibles** : les deux façons de grouper la concaténation de
trois segments consécutifs donnent l'exécution de `𝓗₁ · 𝓗₂ · 𝓗₃`. Lemme dérivé de `exec_mul` et
de l'associativité du monoïde libre, et non hypothèse sur `Ex`. -/
theorem concat_exec_assoc (H₁ H₂ H₃ : FreeMonoid E) (X : 𝔛) :
    M.concat (M.Exec (H₁ * H₂) X) (M.Exec H₃ (histMap Φ (H₁ * H₂) X))
        (M.exec_compat (H₁ * H₂) H₃ X)
      = M.concat (M.Exec H₁ X) (M.Exec (H₂ * H₃) (histMap Φ H₁ X))
        (M.exec_compat H₁ (H₂ * H₃) X) := by
  rw [← M.exec_mul, ← M.exec_mul, mul_assoc]

end ExecModel

/-! ## L'exécution n'est pas déterminée par la transformation terminale -/

/-- Modèle témoin : transitions toutes égales à l'identité, exécution = nombre d'épisodes,
segments toujours compatibles, concaténation = somme. -/
def lengthModel (E 𝔛 : Type*) : ExecModel (fun (_ : E) (x : 𝔛) => x) ℕ where
  Exec H _ := H.toList.length
  Compat _ _ := True
  concat a b _ := a + b
  exec_compat _ _ _ := trivial
  exec_mul H₁ H₂ _ := by simp [FreeMonoid.toList_mul]

/-- **L'exécution complète ne se déduit pas de la seule transformation terminale.** Dans
`lengthModel`, l'histoire `(e)` et l'histoire vide induisent la même transformation (l'identité),
mais leurs exécutions diffèrent. -/
theorem exec_not_determined_by_histMap (e : E) (X : 𝔛) :
    histMap (fun (_ : E) (x : 𝔛) => x) (FreeMonoid.of e) =
        histMap (fun (_ : E) (x : 𝔛) => x) 1 ∧
      (lengthModel E 𝔛).Exec (FreeMonoid.of e) X ≠ (lengthModel E 𝔛).Exec 1 X := by
  refine ⟨rfl, ?_⟩
  simp [lengthModel]

end IWS.AnnexG
