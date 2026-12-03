import IWS.Analysis.ODEUniqueness

/-!
# Courbes intégrales sur une demi-droite : unicité, construction globale, translation

Lemmes génériques pour un champ **autonome** `v : E → E`, **localement lipschitzien**, sur un
espace propre (Annexe G, G10a, jalon P2a ; rapport `docs/AnnexG/G10a_P2a_rapport.md`).

## Contenu

* `eqOn_Icc_min_of_isIntegralCurveOn` : deux solutions sur des horizons finis emboîtés, de même
  valeur initiale, coïncident sur l'horizon commun.
* `eqOn_Ici_of_isIntegralCurveOn_of_locallyLipschitz` : **unicité sur `[a, +∞)`**. Elle ne porte
  que sur `Ici a` ; aucune égalité des courbes avant `a` n'est affirmée.
* `exists_isIntegralCurveOn_Ici_of_forall_Icc` : **construction globale**. Si une solution issue
  de `x` existe sur **tout** horizon fini `[a, b]`, il en existe une sur `[a, +∞)`. La
  construction utilise l'existence sur les horizons `[a, a + n]` **et** l'unicité, qui rend ces
  solutions compatibles ; l'existence n'est jamais déduite de l'unicité seule.
* `IsIntegralCurveOn.comp_add_const_of_mapsTo` : **translation** temporelle d'une courbe
  intégrale d'un champ autonome.

## Ce qui n'est pas supposé

Ni bornitude globale, ni dissipation, ni stabilité, ni convergence. L'existence sur tout horizon
fini est une **hypothèse** de la construction générique ; elle est démontrée pour le champ
scalaire en P1a.

## Sur le recollement

La construction globale identifie, au voisinage de chaque instant, la courbe construite à **une**
solution d'horizon fini (`HasDerivWithinAt.congr_of_eventuallyEq`). Elle ne recolle pas deux
courbes intégrales distinctes en un point de jonction : aucun lemme générique de recollement
analytique n'est introduit.
-/

open Set Filter Topology

namespace IWS.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Translation temporelle** d'une courbe intégrale d'un champ autonome : si `γ` est une courbe
intégrale de `v` sur `S` et si `t ↦ t + s` envoie `T` dans `S`, alors `t ↦ γ (t + s)` est une
courbe intégrale de `v` sur `T`. -/
theorem IsIntegralCurveOn.comp_add_const_of_mapsTo {v : E → E} {γ : ℝ → E} {S T : Set ℝ}
    (h : IsIntegralCurveOn γ (fun _ => v) S) (s : ℝ) (hT : MapsTo (· + s) T S) :
    IsIntegralCurveOn (fun t => γ (t + s)) (fun _ => v) T := by
  intro t ht
  have hd : HasDerivWithinAt (· + s) 1 T t := (hasDerivAt_id t |>.add_const s).hasDerivWithinAt
  have := (h (t + s) (hT ht)).scomp t hd hT
  simpa [Function.comp_def] using this

variable [ProperSpace E]

/-- **Horizons emboîtés** : deux solutions de même valeur initiale, sur `[a, b₁]` et `[a, b₂]`,
coïncident sur `[a, min b₁ b₂]`. -/
theorem eqOn_Icc_min_of_isIntegralCurveOn {v : E → E} (hv : LocallyLipschitz v)
    {γ₁ γ₂ : ℝ → E} {a b₁ b₂ : ℝ} (h₁ : IsIntegralCurveOn γ₁ (fun _ => v) (Icc a b₁))
    (h₂ : IsIntegralCurveOn γ₂ (fun _ => v) (Icc a b₂)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a (min b₁ b₂)) :=
  eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz hv
    (h₁.mono (Icc_subset_Icc_right (min_le_left _ _)))
    (h₂.mono (Icc_subset_Icc_right (min_le_right _ _))) ha

/-- **Unicité sur `[a, +∞)`** pour un champ autonome localement lipschitzien. La conclusion porte
sur `Ici a` seulement. -/
theorem eqOn_Ici_of_isIntegralCurveOn_of_locallyLipschitz {v : E → E} (hv : LocallyLipschitz v)
    {γ₁ γ₂ : ℝ → E} {a : ℝ} (h₁ : IsIntegralCurveOn γ₁ (fun _ => v) (Ici a))
    (h₂ : IsIntegralCurveOn γ₂ (fun _ => v) (Ici a)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Ici a) := fun _ ht =>
  eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz hv (h₁.mono Icc_subset_Ici_self)
    (h₂.mono Icc_subset_Ici_self) ha ⟨ht, le_rfl⟩

/-- **Construction globale** : si, depuis `x`, une courbe intégrale de `v` existe sur **tout**
horizon fini `[a, b]`, alors une courbe intégrale de `v` issue de `x` existe sur `[a, +∞)`.

La courbe est définie, en `t`, par la valeur en `t` d'une solution sur `[a, a + ⌈t − a⌉₊ + 1]` ;
l'unicité sur les horizons emboîtés rend ce choix cohérent. -/
theorem exists_isIntegralCurveOn_Ici_of_forall_Icc {v : E → E} (hv : LocallyLipschitz v)
    (x : E) (a : ℝ)
    (hex : ∀ b, a ≤ b → ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => v) (Icc a b)) :
    ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => v) (Ici a) := by
  -- solutions sur les horizons `[a, a + n]`
  choose Γ hΓ0 hΓ using fun n : ℕ => hex (a + n) (le_add_of_nonneg_right n.cast_nonneg)
  -- compatibilité des horizons emboîtés
  have hagree : ∀ m n : ℕ, ∀ τ ∈ Icc a (a + min m n : ℝ), Γ m τ = Γ n τ := by
    intro m n τ hτ
    have h := eqOn_Icc_min_of_isIntegralCurveOn hv (hΓ m) (hΓ n) ((hΓ0 m).trans (hΓ0 n).symm)
    refine h ⟨hτ.1, hτ.2.trans ?_⟩
    simp [min_add_add_left, Nat.cast_min]
  -- indice d'horizon associé à un instant
  let N : ℝ → ℕ := fun t => ⌈t - a⌉₊ + 1
  have hN : ∀ t, t ≤ a + N t := fun t => by
    have := Nat.le_ceil (t - a)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hN' : ∀ t, t < a + N t := fun t => by
    have := Nat.le_ceil (t - a)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  let γ : ℝ → E := fun t => Γ (N t) t
  -- la courbe construite coïncide avec chaque solution d'horizon fini sur son horizon
  have hγ : ∀ n : ℕ, ∀ τ ∈ Icc a (a + n : ℝ), γ τ = Γ n τ := by
    intro n τ hτ
    refine hagree (N τ) n τ ⟨hτ.1, ?_⟩
    rcases le_total (N τ) n with h | h
    · rw [min_eq_left h]; exact hN τ
    · rw [min_eq_right h]; exact hτ.2
  refine ⟨γ, ?_, fun t ht => ?_⟩
  · rw [hγ 0 a ⟨le_rfl, by simp⟩]; exact hΓ0 0
  · set n := N t
    have htn : t < a + n := hN' t
    have hmem : Icc a (a + n : ℝ) ∈ 𝓝[Ici a] t :=
      mem_nhdsWithin.2 ⟨Iio (a + n), isOpen_Iio, htn, fun τ hτ => ⟨hτ.2, hτ.1.le⟩⟩
    have hd := (hΓ n t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem
    have heq : γ =ᶠ[𝓝[Ici a] t] Γ n := by
      filter_upwards [hmem] with τ hτ using hγ n τ hτ
    have ht' : γ t = Γ n t := hγ n t ⟨ht, htn.le⟩
    rw [ht']
    exact hd.congr_of_eventuallyEq heq ht'

end IWS.Analysis
