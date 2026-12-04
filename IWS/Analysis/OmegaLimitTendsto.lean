import IWS.Analysis.OmegaLimitCurve

/-!
# Ensemble ω-limite d'une courbe convergente

Lemme générique (Annexe G, G10a, jalon P3 ; rapport `docs/AnnexG/G10a_P3_rapport.md`) : dans un
espace séparé, une courbe qui converge vers `x` le long d'un filtre non trivial a pour ensemble
ω-limite le singleton `{x}`.

Seule cette égalité est établie. Le module ne dit rien des courbes non convergentes, et
n'introduit aucune notion d'attracteur.
-/

open Set Filter Topology

namespace IWS.Analysis

variable {τ β : Type*} [TopologicalSpace β] [T2Space β]

/-- **Courbe convergente** : `γ → x` le long de `f` (non trivial) donne `ω(γ) = {x}`. -/
theorem omegaLimit_curve_eq_singleton_of_tendsto {f : Filter τ} [f.NeBot] {γ : τ → β} {x : β}
    (h : Tendsto γ f (𝓝 x)) : omegaLimit f (fun t (_ : Unit) => γ t) univ = {x} := by
  ext y
  rw [mem_omegaLimit_curve_iff, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := t2_separation hne
    obtain ⟨t, htu, htv⟩ := ((hy u (hu.mem_nhds hyu)).and_eventually (h.eventually_mem (hv.mem_nhds hxv))).exists
    exact Set.disjoint_left.1 huv htu htv
  · rintro rfl n hn
    exact (h.eventually_mem hn).frequently

end IWS.Analysis
