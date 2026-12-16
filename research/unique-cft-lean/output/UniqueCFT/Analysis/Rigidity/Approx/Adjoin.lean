module

public import UniqueCFT.Analysis.Rigidity.Approx.Resolution
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename
public import UniqueCFT.Analysis.Rigidity.Approx.DerivativeRename
public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import Mathlib.Data.Fin.Tuple.Embedding

/-! Add one equation involving a fresh coordinate after the existing
equations. The old derivative block is unchanged under renaming. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Triangular

open MvPowerSeries

variable {δ τ : Type} {n : ℕ}

def appendIndex (j : Fin n ↪ δ) : Fin (n+1) ↪ Option δ :=
  Fin.Embedding.snoc (j.trans ⟨some,Option.some_injective _⟩) (a := none) (by simp)

def appendEquations [Finite δ] (g : Fin n → MvPowerSeries δ ℂ)
    (p : MvPowerSeries (Option δ) ℂ) : Fin (n+1) → MvPowerSeries (Option δ) ℂ :=
  Fin.snoc (fun i => rename some (g i)) p

theorem append_cast (j : Fin n ↪ δ) (i : Fin n) :
    appendIndex j i.castSucc = some (j i) := by
  rw [appendIndex,Fin.Embedding.snoc_castSucc]
  rfl

theorem append_last (j : Fin n ↪ δ) : appendIndex j (Fin.last n) = none :=
  Fin.Embedding.snoc_last

variable [Finite δ] {W : Option δ → MvPowerSeries τ ℂ}
  {g : Fin n → MvPowerSeries δ ℂ} {j : Fin n ↪ δ} {p : MvPowerSeries (Option δ) ℂ}

theorem append (h : Triangular g j (fun i => W (some i)))
    (hz : ∀ i, constantCoeff (W i) = 0) (hp : Conv p) (hr : subst W p = 0)
    (hd : subst W (pderiv none p) ≠ 0) :
    Triangular (appendEquations g p) (appendIndex j) W := by
  refine ⟨hz,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [appendEquations,Fin.snoc_last]; exact hp
    | cast i => rw [appendEquations,Fin.snoc_castSucc]; exact (h.conv i).rename some
  · intro i
    cases i using Fin.lastCases with
    | last => rw [appendEquations,Fin.snoc_last]; exact hr
    | cast i => rw [appendEquations,Fin.snoc_castSucc,subst_rename_some hz]; exact h.root i
  · intro i
    cases i using Fin.lastCases with
    | last => rw [append_last,appendEquations,Fin.snoc_last]; exact hd
    | cast i =>
      rw [append_cast,appendEquations,Fin.snoc_castSucc,pderiv_some_rename,
        subst_rename_some hz]
      exact h.diag i
  intro i l hlt
  cases i using Fin.lastCases with
  | last => exact (hlt.not_ge (Fin.le_last _)).elim
  | cast i =>
    rw [appendEquations,Fin.snoc_castSucc]
    cases l using Fin.lastCases with
    | last => rw [append_last,pderiv_none_rename]
    | cast l =>
      rw [append_cast,pderiv_some_rename,h.upper i l (by exact hlt),map_zero]

theorem old_equation (hz : ∀ i, constantCoeff (W i) = 0)
    (hr : ∀ i, subst W (appendEquations g p i) = 0) (i : Fin n) :
    subst (fun j => W (some j)) (g i) = 0 := by
  have hh := hr i.castSucc
  rwa [appendEquations,Fin.snoc_castSucc,subst_rename_some hz] at hh

theorem new_equation (hr : ∀ i, subst W (appendEquations g p i) = 0) :
    subst W p = 0 := by
  have hh := hr (Fin.last n)
  rwa [appendEquations,Fin.snoc_last] at hh

end UniqueCFT.Rigidity.Approx.Triangular
end
