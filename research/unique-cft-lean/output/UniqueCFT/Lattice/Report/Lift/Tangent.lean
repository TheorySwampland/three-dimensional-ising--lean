module

public import UniqueCFT.Lattice.Report.Lift.Legal
public import UniqueCFT.Lattice.Report.Lift.Components
public import UniqueCFT.Lattice.Report.Lift.Bound
public import UniqueCFT.Lattice.Report.Lift.Perturb

/-! A simultaneous change of the fine rows and the gain defines a
bounded local direction in the same slot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (hs : Interior P i n) (L : Direction P i) (α β : ℝ)

def responseDirection : Direction P i where
  val := response K L n hn Δ α β
  localAt := by
    obtain ⟨_,_,hr,hK⟩ := h.support
    exact hs.response (hK.mono hr.le) h.lower P.menu.pos L Δ α β
  bounded := response_bounded K L n hn Δ α β
  zero := response_total K L n hn Δ α β
  flip := fun b X => response_flip L n hn Δ α β b X h.flip

@[simp] theorem responseDirection_val :
    (responseDirection h hs L α β).val = response K L n hn Δ α β := rfl

end UniqueCFT.Report.Lift
end
