import IWS.AnnexG.Executions
import IWS.AnnexG.ScalarInstance.Transitions

/-!
# Annexe G, G10a, palier P1b : modèle d'exécution à raccord effectif des états

Instanciation de `ExecModel` (G2) au-dessus des transitions `Phi p w hlam`. Dossier :
`docs/AnnexG/G10a_faisabilite.md`, § 3.4, § 13.3 (obligations O7, O8) ; rapport :
`docs/AnnexG/G10a_P1b_rapport.md`.

## Représentation

* `Segment` : un épisode, son état initial et un chemin `ℝ → ℝ³`.
* `Run` : état initial, liste de segments, état final. Le dossier écrit ce type
  `ℝ³ × List Seg × ℝ³` ; on le nomme par une structure, à contenu identique.
* `execModel p w hlam` : `Exec_𝓗(z)` est la suite des segments canoniques des épisodes de `𝓗`,
  chacun depuis l'état atteint ; `Compat r₁ r₂` est l'**égalité effective** de l'état final de
  `r₁` et de l'état initial de `r₂` ; `concat` concatène les listes. Les champs `exec_compat` et
  `exec_mul` sont **démontrés**, sans hypothèse d'existence provisoire : l'existence vient de
  P1a, et `0 ≤ p.lam` est un argument explicite.

## Validité

Un élément de `Run` n'est pas, en général, une exécution. On distingue :
* `RunValid` : chaîne de segments **canoniques** raccordés (`IsChain`) ;
* `runValid_iff` : les exécutions valides sont **exactement** les `Exec_𝓗(z)` ;
* `exists_compat_not_runValid` : la compatibilité seule ne donne pas la validité ;
* `RunValid.concat` : la concaténation de deux exécutions valides compatibles est valide.

## Trois notions distinctes

* **Concaténation de listes** : `concat` (aucune condition analytique).
* **Continuité au raccord** : dans une chaîne valide, la valeur finale de chaque chemin est l'état
  initial du segment suivant (`IsChain.path_dur`, `IsChain.path_zero`) ; chaque chemin est continu
  (`continuous_canonicalPath`).
* **Recollement analytique** de courbes intégrales : **non** utilisé ici (réservé au palier 2).
  Aucune dérivabilité n'est exigée aux frontières entre épisodes, de forçages éventuellement
  différents.

## Ce qui n'est pas fait

Aucune normalisation des histoires : une lettre de durée nulle et `act 0 T` / `delay T` produisent
des exécutions distinctes (`exec_of_ne_exec_one`, `exec_act_zero_ne_exec_delay`), bien que leurs
transitions coïncident.
-/

open Set
open scoped NNReal
open IWS.AnnexC IWS.AnnexD

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

/-- Segment d'exécution : épisode, état initial, chemin. Le type n'impose aucune validité. -/
@[ext] structure Segment where
  /-- Épisode parcouru. -/
  ep : Episode
  /-- État initial du segment. -/
  start : ℝ³
  /-- Chemin représentant le segment (pertinent sur `[0, ep.dur]`). -/
  path : ℝ → ℝ³

/-- Exécution représentée : état initial, segments, état final. Le type n'impose aucune
validité. -/
@[ext] structure Run where
  /-- État initial. -/
  start : ℝ³
  /-- Segments successifs. -/
  segs : List Segment
  /-- État final. -/
  stop : ℝ³

variable (p : ScalarParams) (w : ℝ) (hlam : 0 ≤ p.lam)

/-- Segment canonique de l'épisode `e` depuis `z`. -/
noncomputable def canonicalSegment (e : Episode) (z : ℝ³) : Segment :=
  ⟨e, z, canonicalPath p w hlam e z⟩

/-- Segments canoniques successifs d'une liste d'épisodes, chacun depuis l'état atteint. -/
noncomputable def segments : List Episode → ℝ³ → List Segment
  | [], _ => []
  | e :: l, z => canonicalSegment p w hlam e z :: segments l (Phi p w hlam e z)

theorem segments_append (l₁ l₂ : List Episode) (z : ℝ³) :
    segments p w hlam (l₁ ++ l₂) z =
      segments p w hlam l₁ z ++ segments p w hlam l₂ (l₁.foldl (fun x e => Phi p w hlam e x) z) := by
  induction l₁ generalizing z with
  | nil => rfl
  | cons e l ih => simp [segments, ih]

/-- **Modèle d'exécution scalaire** à raccord effectif des états. -/
noncomputable def execModel : ExecModel (Phi p w hlam) Run where
  Exec H z := ⟨z, segments p w hlam H.toList z, histMap (Phi p w hlam) H z⟩
  Compat r₁ r₂ := r₁.stop = r₂.start
  concat r₁ r₂ _ := ⟨r₁.start, r₁.segs ++ r₂.segs, r₂.stop⟩
  exec_compat _ _ _ := rfl
  exec_mul H₁ H₂ z := by
    simp only [FreeMonoid.toList_mul, segments_append, histMap_mul_apply]
    rfl

@[simp] theorem execModel_exec_start (H : FreeMonoid Episode) (z : ℝ³) :
    ((execModel p w hlam).Exec H z).start = z := rfl

@[simp] theorem execModel_exec_segs (H : FreeMonoid Episode) (z : ℝ³) :
    ((execModel p w hlam).Exec H z).segs = segments p w hlam H.toList z := rfl

@[simp] theorem execModel_exec_stop (H : FreeMonoid Episode) (z : ℝ³) :
    ((execModel p w hlam).Exec H z).stop = histMap (Phi p w hlam) H z := rfl

/-- La compatibilité est l'égalité effective des états de raccord. -/
theorem execModel_compat_iff (r₁ r₂ : Run) :
    (execModel p w hlam).Compat r₁ r₂ ↔ r₁.stop = r₂.start := Iff.rfl

/-! ## Validité des exécutions représentées -/

/-- `IsChain z l z'` : `l` est une suite de segments **canoniques** raccordés, de `z` à `z'`. -/
def IsChain : ℝ³ → List Segment → ℝ³ → Prop
  | z, [], z' => z = z'
  | z, s :: l, z' =>
    s.start = z ∧ s.path = canonicalPath p w hlam s.ep z ∧ IsChain (Phi p w hlam s.ep z) l z'

/-- Une exécution représentée est **valide** si ses segments forment une chaîne canonique de son
état initial à son état final. -/
def RunValid (r : Run) : Prop := IsChain p w hlam r.start r.segs r.stop

theorem canonicalSegment_eq_iff (e : Episode) (z : ℝ³) (s : Segment) :
    canonicalSegment p w hlam e z = s ↔
      e = s.ep ∧ z = s.start ∧ canonicalPath p w hlam e z = s.path := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact Segment.ext h1 h2 h3

/-- Caractérisation des chaînes : une chaîne est la suite des segments canoniques de ses
épisodes, et son état final est l'état atteint. -/
theorem isChain_iff (z : ℝ³) (l : List Segment) (z' : ℝ³) :
    IsChain p w hlam z l z' ↔
      segments p w hlam (l.map Segment.ep) z = l ∧
        (l.map Segment.ep).foldl (fun x e => Phi p w hlam e x) z = z' := by
  induction l generalizing z with
  | nil => simp [IsChain, segments]
  | cons s l ih =>
    simp only [IsChain, List.map_cons, segments, List.cons.injEq, List.foldl_cons, ih,
      canonicalSegment_eq_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨trivial, h1.symm, h2.symm⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨-, h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1.symm, h2.symm, h3, h4⟩

theorem isChain_segments (l : List Episode) (z : ℝ³) :
    IsChain p w hlam z (segments p w hlam l z) (l.foldl (fun x e => Phi p w hlam e x) z) := by
  induction l generalizing z with
  | nil => rfl
  | cons e l ih => exact ⟨rfl, rfl, ih _⟩

/-- Les exécutions produites par `execModel` sont valides. -/
theorem runValid_exec (H : FreeMonoid Episode) (z : ℝ³) :
    RunValid p w hlam ((execModel p w hlam).Exec H z) :=
  isChain_segments p w hlam H.toList z

/-- **Les exécutions valides sont exactement les `Exec_𝓗(z)`**, pour l'histoire formée des
épisodes de leurs segments, depuis leur état initial. -/
theorem runValid_iff (r : Run) :
    RunValid p w hlam r ↔
      (execModel p w hlam).Exec (FreeMonoid.ofList (r.segs.map Segment.ep)) r.start = r := by
  rw [RunValid, isChain_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Run.ext rfl h1 h2
  · intro h
    have h1 := congrArg Run.segs h
    have h2 := congrArg Run.stop h
    exact ⟨h1, h2⟩

theorem runValid_iff_exists (r : Run) :
    RunValid p w hlam r ↔ ∃ H z, (execModel p w hlam).Exec H z = r := by
  constructor
  · intro h; exact ⟨_, _, ((runValid_iff p w hlam r).1 h)⟩
  · rintro ⟨H, z, rfl⟩; exact runValid_exec p w hlam H z

theorem IsChain.append {z₁ z₂ z₃ : ℝ³} {l₁ l₂ : List Segment} (h₁ : IsChain p w hlam z₁ l₁ z₂)
    (h₂ : IsChain p w hlam z₂ l₂ z₃) : IsChain p w hlam z₁ (l₁ ++ l₂) z₃ := by
  induction l₁ generalizing z₁ with
  | nil => cases h₁; exact h₂
  | cons s l ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- La concaténation de deux exécutions valides **compatibles** est valide. -/
theorem RunValid.concat {r₁ r₂ : Run} (h₁ : RunValid p w hlam r₁) (h₂ : RunValid p w hlam r₂)
    (hc : (execModel p w hlam).Compat r₁ r₂) :
    RunValid p w hlam ((execModel p w hlam).concat r₁ r₂ hc) :=
  IsChain.append p w hlam h₁ (hc ▸ h₂)

/-- Une exécution représentée sans segment n'est valide que si ses états initial et final
coïncident. -/
theorem runValid_nil_iff (z z' : ℝ³) : RunValid p w hlam ⟨z, [], z'⟩ ↔ z = z' := Iff.rfl

/-- **La compatibilité ne garantit pas la validité** : il existe deux éléments compatibles de
`Run` dont le premier n'est pas une exécution. -/
theorem exists_compat_not_runValid :
    ∃ r₁ r₂ : Run, (execModel p w hlam).Compat r₁ r₂ ∧ ¬ RunValid p w hlam r₁ := by
  obtain ⟨z', hz'⟩ := exists_ne (0 : ℝ³)
  exact ⟨⟨0, [], z'⟩, ⟨z', [], z'⟩, rfl, fun h => hz' h.symm⟩

/-! ## Continuité au raccord -/

/-- Dans une chaîne valide, le premier chemin part de l'état courant. -/
theorem IsChain.path_zero {z z' : ℝ³} {s : Segment} {l : List Segment}
    (h : IsChain p w hlam z (s :: l) z') : s.path 0 = z := by
  rw [h.2.1]; exact canonicalPath_zero hlam s.ep z

/-- Dans une chaîne valide, le premier chemin aboutit, en fin d'épisode, à l'état initial du reste
de la chaîne. Avec `IsChain.path_zero`, c'est la **continuité au raccord** ; aucune dérivabilité
n'est affirmée en ce point. -/
theorem IsChain.path_dur {z z' : ℝ³} {s : Segment} {l : List Segment}
    (h : IsChain p w hlam z (s :: l) z') :
    s.path s.ep.dur = Phi p w hlam s.ep z ∧ IsChain p w hlam (Phi p w hlam s.ep z) l z' := by
  refine ⟨?_, h.2.2⟩
  rw [h.2.1]; exact canonicalPath_dur hlam s.ep z

/-- Raccord de deux segments consécutifs d'une chaîne valide. -/
theorem IsChain.junction {z z' : ℝ³} {s₁ s₂ : Segment} {l : List Segment}
    (h : IsChain p w hlam z (s₁ :: s₂ :: l) z') : s₁.path s₁.ep.dur = s₂.path 0 := by
  rw [(h.path_dur p w hlam).1, (h.2.2.path_zero p w hlam)]

/-- Les chemins des segments d'une chaîne valide sont continus. -/
theorem IsChain.continuous_path {z z' : ℝ³} {l : List Segment} (h : IsChain p w hlam z l z')
    {s : Segment} (hs : s ∈ l) : Continuous s.path := by
  induction l generalizing z with
  | nil => cases hs
  | cons s' l ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [h.2.1]; exact continuous_canonicalPath hlam _ z
    · exact ih h.2.2 hs

/-! ## Aucune normalisation des histoires -/

/-- L'exécution d'une lettre, même de durée nulle, diffère de celle de l'histoire vide. -/
theorem exec_of_ne_exec_one (e : Episode) (z : ℝ³) :
    (execModel p w hlam).Exec (FreeMonoid.of e) z ≠ (execModel p w hlam).Exec 1 z := by
  intro h
  have := congrArg (fun r => r.segs.length) h
  simp [segments] at this

/-- **Durée nulle** : même transition que l'histoire vide, exécutions distinctes. -/
theorem zero_dur_same_transition_distinct_exec {e : Episode} (he : e.dur = 0) (z : ℝ³) :
    histMap (Phi p w hlam) (FreeMonoid.of e) = histMap (Phi p w hlam) 1 ∧
      (execModel p w hlam).Exec (FreeMonoid.of e) z ≠ (execModel p w hlam).Exec 1 z :=
  ⟨histMap_of_dur_eq_zero hlam he, exec_of_ne_exec_one p w hlam e z⟩

/-- `act 0 T` et `delay T` : mêmes transitions, mêmes chemins, exécutions distinctes (l'épisode
est enregistré dans le segment). -/
theorem exec_act_zero_ne_exec_delay (T : ℝ≥0) (z : ℝ³) :
    (execModel p w hlam).Exec (FreeMonoid.of (.act 0 T)) z ≠
      (execModel p w hlam).Exec (FreeMonoid.of (.delay T)) z := by
  intro h
  have := congrArg (fun r => (r.segs.map Segment.ep)) h
  simp [segments, canonicalSegment] at this

end IWS.AnnexG.ScalarInstance
