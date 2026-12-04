import IWS.AnnexG.Executions

/-!
# Programme H–K : modèle d'exécution par trace (outil commun)

Outil commun des annexes H à K (arbitrage A-7, emplacement `IWS/AnnexHIJK/`), introduit en HK4
parce que la présentation figée du jouet de l'annexe K en a besoin. `IWS/AnnexG/` n'est pas
modifié.

`traceModel Φ` est le modèle d'exécution dont l'exécution est la liste des états visités après
chaque épisode, de concaténation démontrée (`traceList_append`).
-/

namespace IWS.AnnexHIJK

open IWS.AnnexG

variable {E 𝔛 : Type*}

/-- Suite des états visités après chaque épisode. -/
def traceList (Φ : E → 𝔛 → 𝔛) : List E → 𝔛 → List 𝔛
  | [], _ => []
  | e :: l, x => Φ e x :: traceList Φ l (Φ e x)

theorem traceList_append (Φ : E → 𝔛 → 𝔛) (l₁ l₂ : List E) (x : 𝔛) :
    traceList Φ (l₁ ++ l₂) x =
      traceList Φ l₁ x ++ traceList Φ l₂ (l₁.foldl (fun x e => Φ e x) x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons e l ih => simp [traceList, ih]

/-- **Modèle d'exécution par trace** : `Exec_𝓗(X)` est la liste des états visités. -/
def traceModel (Φ : E → 𝔛 → 𝔛) : ExecModel Φ (List 𝔛) where
  Exec H X := traceList Φ H.toList X
  Compat _ _ := True
  concat a b _ := a ++ b
  exec_compat _ _ _ := trivial
  exec_mul H₁ H₂ X := by simp [FreeMonoid.toList_mul, traceList_append, histMap]

end IWS.AnnexHIJK
