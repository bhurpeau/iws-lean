import IWS.AnnexH.Threshold

/-!
# Annexe H, HK1b : modèle jouet non dégénéré et témoins

Dossier : `docs/HIJK/HK0_conception.md`, § 2.4 et § 15 (A-4). Le jouet vérifie les hypothèses au
niveau **N1** ; (E3) littérale en est **déduite**.

* État `ℝ × ℝ × ℝ × ℕ` : mécanique `y`, résidu `p`, contenu `s`, compteur caché `o`.
* Épisodes : `act a` (`y, p, s += a`), `delay` (`p := 0`, extinction exacte), `regraine`
  (`y := 0`), `bend` (`s := 1 + s²`) ; chacun incrémente `o`.
* Lecture binaire terminale `𝟏{1 ≤ s + p}`.

Témoins :
* plusieurs réponses (`toy_omega_separates`), réduction effective (`toy_compression`), variable
  cachée différente (`toy_hidden_differs`) ;
* `toy_extinction_needed` : **non-suppression générale** de (E2), et non sa nécessité dans chaque
  modèle ;
* CN-H2 dans un modèle de H : solution sans bascule par tangence (`toy_tangent_not_switch`) et à
  l'extrémité gauche d'un domaine intervalle (`toy_endpoint_not_switch`) ; bascule effective
  (`toy_switch_interior`) ;
* (E3) littérale sans autonomie dynamique du résumé (`drift_E3Resp`, `drift_not_E3Dyn`).
-/

namespace IWS.AnnexH.Toy

open Set Filter Topology IWS.AnnexG IWS.Analysis IWS.AnnexH

/-- Épisodes du jouet. -/
inductive Ep
  | act (a : ℝ)
  | delay
  | regraine
  | bend

/-- Transitions du jouet. -/
def phi : Ep → ℝ × ℝ × ℝ × ℕ → ℝ × ℝ × ℝ × ℕ
  | .act a, (y, p, s, o) => (y + a, p + a, s + a, o + 1)
  | .delay, (y, _, s, o) => (y, 0, s, o + 1)
  | .regraine, (_, p, s, o) => (0, p, s, o + 1)
  | .bend, (y, p, s, o) => (y, p, 1 + s ^ 2, o + 1)

/-- Dynamique résumée, qui ne lit pas `o`. -/
def psi : Ep → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | .act a, (y, p, s) => (y + a, p + a, s + a)
  | .delay, (y, _, s) => (y, 0, s)
  | .regraine, (_, p, s) => (0, p, s)
  | .bend, (y, p, s) => (y, p, 1 + s ^ 2)

/-- Lecture binaire `𝟏{1 ≤ s + p}`, fonction du résumé. -/
noncomputable def tau (X : ℝ × ℝ × ℝ) : Bool := decide (1 ≤ X.2.2 + X.2.1)

/-- Réponse terminale du jouet. -/
noncomputable abbrev resp := terminalResponse phi (tau ∘ hproj)

theorem E3Dyn_toy : E3Dyn phi psi := by
  rintro (a | _ | _ | _) ⟨y, p, s, o⟩ <;> rfl

theorem E1_toy : IsRegraine phi .regraine 0 := by
  rintro ⟨y, p, s, o⟩; rfl

/-- (E3) littérale, **déduite** de (E3) dynamique par le pont terminal. -/
theorem E3_toy : E3Resp resp univ 0 := e3Resp_of_e3Dyn E3Dyn_toy tau _ 0

/-- Accessibilité de l'extinction **dans le jouet** : le délai l'assure depuis tout état. -/
theorem delay_extinct (X : ℝ × ℝ × ℝ × ℕ) : phi .delay X ∈ (Extinct : Set (ℝ × ℝ × ℝ × ℕ)) := by
  obtain ⟨y, p, s, o⟩ := X; rfl

theorem omega_toy (o₀ : ℕ) (s : ℝ) : omegaH resp 0 o₀ 1 s = closedThreshold 1 s := by
  simp [omegaH, terminalResponse, tau, closedThreshold]

/-- `Ω` prend plusieurs valeurs. -/
theorem toy_omega_separates : omegaH resp 0 0 1 0 = false ∧ omegaH resp 0 0 1 1 = true := by
  simp [omega_toy, closedThreshold]

/-- Les états atteints diffèrent par la variable cachée : (E3) n'est pas une égalité d'états. -/
theorem toy_hidden_differs :
    histMap phi (FreeMonoid.of (.act 1) * FreeMonoid.of .delay) (0, 0, 0, 0) ≠
      histMap phi (FreeMonoid.of (.act 2) * FreeMonoid.of (.act (-1)) * FreeMonoid.of .delay)
        (0, 0, 0, 0) := by
  simp [histMap, phi]

/-- **Témoin de non-suppression générale de (E2)** : dans ce jouet, à contenu égal, un résidu non
éteint change la réponse. -/
theorem toy_extinction_needed :
    resp (phi .regraine (0, 0, 0, 0)) 1 ≠ resp (phi .regraine (0, 1, 0, 0)) 1 := by
  simp [terminalResponse, tau, phi]

/-- **Réduction effective** (`cor:H-compression-sous-critique`) : deux histoires distinctes,
depuis des états initiaux distincts, de même contenu survivant, ont la même réponse à toute
sonde. -/
theorem toy_compression (Pr : FreeMonoid Ep) :
    resp (0, 0, 0, 0) (FreeMonoid.of (.act 1) * FreeMonoid.of .delay * FreeMonoid.of .regraine * Pr) =
      resp (5, 0, 0, 7) (FreeMonoid.of (.act 2) * FreeMonoid.of (.act (-1)) * FreeMonoid.of .delay *
        FreeMonoid.of .regraine * Pr) :=
  terminal_compression E1_toy E3_toy (by simp [Extinct, histMap, phi])
    (by simp [Extinct, histMap, phi]) (by simp [writeMap, histMap, phi]; norm_num) (mem_univ Pr)

/-! ### Famille préfixée et correction CN-H2 -/

/-- Famille alignée initiale `X₀(s₀) = (0, 0, s₀, 0)`. -/
def X₀ (s₀ : ℝ) : ℝ × ℝ × ℝ × ℕ := (0, 0, s₀, 0)

/-- Carte d'écriture scalaire à valeurs dans `Λ = univ`. -/
def SA (F : ℝ → ℝ) (s₀ : ℝ) : (univ : Set ℝ) := ⟨F s₀, trivial⟩

/-- Réponse de la famille préfixée par `𝒜`, regraine, sonde vide. -/
noncomputable def famResp (A : FreeMonoid Ep) (s₀ : ℝ) : Bool :=
  resp (X₀ s₀) (A * FreeMonoid.of .regraine * 1)

/-- Raccord à `cor:H-prediction-prefixe` : sur tout `I`, la réponse de la famille est
`Ω ∘ S_𝒜` dès que le préfixe éteint et écrit `F`. -/
theorem famResp_eqOn (A : FreeMonoid Ep) (F : ℝ → ℝ) (I : Set ℝ)
    (hext : ∀ s₀ ∈ I, histMap phi A (X₀ s₀) ∈ (Extinct : Set (ℝ × ℝ × ℝ × ℕ)))
    (hw : ∀ s₀ ∈ I, writeMap phi A (X₀ s₀) = F s₀) :
    EqOn (famResp A) ((fun s : (univ : Set ℝ) => closedThreshold 1 s) ∘ SA F) I := by
  intro s₀ hs₀
  have := terminal_family_eq E1_toy E3_toy 0 Subtype.val X₀ A (SA F) hext hw (mem_univ 1) hs₀
  simp only [Function.comp_apply, omega_toy] at this ⊢
  exact this

theorem act_delay_ext (a s₀ : ℝ) :
    histMap phi (FreeMonoid.of (.act a) * FreeMonoid.of .delay) (X₀ s₀) ∈
      (Extinct : Set (ℝ × ℝ × ℝ × ℕ)) := by
  simp [Extinct, histMap, phi, X₀]

theorem act_delay_write (a s₀ : ℝ) :
    writeMap phi (FreeMonoid.of (.act a) * FreeMonoid.of .delay) (X₀ s₀) = s₀ + a := by
  simp [writeMap, histMap, phi, X₀]

/-- **Bascule effective** : écriture par translation `s₀ ↦ s₀ + 1/2`, domaine `I = ℝ` ; `b = 1/2`
est une bascule. -/
theorem toy_switch_interior :
    IsSwitch univ (famResp (FreeMonoid.of (.act (1 / 2)) * FreeMonoid.of .delay)) (1 / 2) := by
  have hf := famResp_eqOn _ (fun s₀ => s₀ + 1 / 2) univ (fun s₀ _ => act_delay_ext _ s₀)
    (fun s₀ _ => act_delay_write _ s₀)
  rw [prefixed_isSwitch_iff_translation (δ := 1 / 2) (sStar := 1) hf (fun _ _ => rfl)
    (fun _ _ => rfl)]
  exact ⟨trivial, by norm_num, 0, trivial, by norm_num⟩

/-- **Extrémité gauche d'un domaine intervalle** : même écriture, `I = [1/2, +∞)` ; `b = 1/2`
résout `b + δ = s*` mais n'est pas une bascule. -/
theorem toy_endpoint_not_switch :
    (1 / 2 : ℝ) + 1 / 2 = 1 ∧
      ¬ IsSwitch (Ici (1 / 2)) (famResp (FreeMonoid.of (.act (1 / 2)) * FreeMonoid.of .delay))
        (1 / 2) := by
  have hf := famResp_eqOn _ (fun s₀ => s₀ + 1 / 2) (Ici (1 / 2)) (fun s₀ _ => act_delay_ext _ s₀)
    (fun s₀ _ => act_delay_write _ s₀)
  rw [prefixed_isSwitch_iff_translation (δ := 1 / 2) (sStar := 1) hf (fun _ _ => rfl)
    (fun _ _ => rfl)]
  refine ⟨by norm_num, fun ⟨_, _, u, hu, hlt⟩ => ?_⟩
  exact absurd (mem_Ici.1 hu) (not_le.2 hlt)

theorem bend_delay_ext (s₀ : ℝ) :
    histMap phi (FreeMonoid.of .bend * FreeMonoid.of .delay) (X₀ s₀) ∈
      (Extinct : Set (ℝ × ℝ × ℝ × ℕ)) := by
  simp [Extinct, histMap, phi, X₀]

theorem bend_delay_write (s₀ : ℝ) :
    writeMap phi (FreeMonoid.of .bend * FreeMonoid.of .delay) (X₀ s₀) = 1 + s₀ ^ 2 := by
  simp [writeMap, histMap, phi, X₀]

/-- **Solution sans bascule (tangence) dans un modèle de H** : écriture `S_𝒜(s₀) = 1 + s₀²`,
`s* = 1` ; `b = 0` résout l'équation de seuil mais n'est pas une bascule. La forme non corrigée
« les bascules sont les solutions » est donc fausse dans ce modèle ; l'inclusion de
`cor:H-localisation-bascules` y est stricte. -/
theorem toy_tangent_not_switch :
    writeMap phi (FreeMonoid.of .bend * FreeMonoid.of .delay) (X₀ 0) = 1 ∧
      ¬ IsSwitch univ (famResp (FreeMonoid.of .bend * FreeMonoid.of .delay)) 0 := by
  refine ⟨by rw [bend_delay_write]; norm_num, fun h => ?_⟩
  have hf := famResp_eqOn _ (fun s₀ => 1 + s₀ ^ 2) univ (fun s₀ _ => bend_delay_ext s₀)
    (fun s₀ _ => bend_delay_write s₀)
  rw [isSwitch_congr hf] at h
  exact h.2 (Eventually.of_forall fun u => by
    simp [SA, closedThreshold, sq_nonneg])

/-! ### (E3) littérale sans autonomie dynamique du résumé -/

/-- Dérive : la variable cachée agit sur `y`, que la lecture ne lit pas. -/
def drift (_ : Unit) (X : ℝ × ℝ × ℝ × ℕ) : ℝ × ℝ × ℝ × ℕ := (X.1 + X.2.2.2, X.2.1, X.2.2.1, X.2.2.2)

/-- Lecture qui ignore `y`. -/
noncomputable def tauPS (X : ℝ × ℝ × ℝ) : Bool := decide (1 ≤ X.2.2 + X.2.1)

theorem drift_histMap_ps (H : FreeMonoid Unit) (X : ℝ × ℝ × ℝ × ℕ) :
    (histMap drift H X).2.1 = X.2.1 ∧ (histMap drift H X).2.2 = X.2.2 := by
  simp only [histMap]
  induction H.toList generalizing X with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    simp only [List.foldl_cons]
    exact ih (drift e X)

/-- (E3) littérale est satisfaite. -/
theorem drift_E3Resp : E3Resp (terminalResponse drift (tauPS ∘ hproj)) univ (0 : ℝ) := by
  intro Pr _ s o o'
  have ha := drift_histMap_ps Pr (0, 0, s, o)
  have hb := drift_histMap_ps Pr (0, 0, s, o')
  have ha1 : (histMap drift Pr (0, 0, s, o)).2.2.1 = s := congrArg Prod.fst ha.2
  have hb1 : (histMap drift Pr (0, 0, s, o')).2.2.1 = s := congrArg Prod.fst hb.2
  simp only [terminalResponse, Function.comp_apply, tauPS, hproj, ha1, hb1, ha.1, hb.1]

/-- … mais le résumé n'a pas de dynamique autonome : (E3) dynamique échoue. La suffisance
comportementale n'est pas l'autonomie dynamique du résumé. -/
theorem drift_not_E3Dyn : ¬ ∃ Ψ, E3Dyn drift Ψ := by
  rintro ⟨Ψ, h⟩
  have h0 := h () (0, 0, 0, 0)
  have h1 := h () (0, 0, 0, 1)
  simp only [hproj, drift] at h0 h1
  rw [← h0] at h1
  simp at h1

end IWS.AnnexH.Toy
