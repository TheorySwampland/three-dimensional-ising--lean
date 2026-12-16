module

public import UniqueCFT.Lattice.Report.Null.Resampling.RegularEnergy
public import UniqueCFT.Lattice.Report.Null.Resampling.Span

/-! One-site compatibility holds first on actual conditional laws.
The identity is linear and continuous in the radial coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Allowed (evaluation)
open scoped Classical TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A]
  {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
  (w : Weight) (a : P.menu.A)

theorem physical_consistent {s : ℕ} (W : Allowed P s) : Consistent w a (W.radial w a) := by
  intro k x z d c
  let f := region W.conditional (box k) x (fun _ => a)
  have hf : Brook.Compatible f (entry W.conditional (box k) x) :=
    W.limit.compatible x (fun _ => a)
  apply Real.exp_injective
  rw [Real.exp_sub,W.read_radial,W.read_radial,W.q_evaluation,W.q_evaluation,
    Law.logRatio_sub,Law.logRatio_sub,sub_sub_sub_cancel_right,Real.exp_sub,
    Real.exp_log (Law.positive _ _),Real.exp_log (Law.positive _ _)]
  simp only [W.score_radial,hf.weight_eq,div_div_div_cancel_right₀ (f.positive (fun _ => a)).ne']
  exact hf d z c

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem consistent_of_span {v : Space P.menu.A}
    (hv : v ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure) :
    Consistent w a v := by
  intro k x z d c
  let D := (score w x (Function.update z d c) (fun _ => a) - score w x z (fun _ => a)) -
    (read w (evaluation d.val (overwrite (box k) x z) c) -
      read w (evaluation d.val (overwrite (box k) x z) (z d)))
  have hs : P.states w a ⊆ (D.ker : Set (Space P.menu.A)) := by
    refine closure_minimal ?_ D.isClosed_ker
    rintro _ ⟨_,W,rfl⟩
    exact sub_eq_zero.mpr (physical_consistent w a W x z d c)
  have hc : (Submodule.span ℝ (P.states w a)).topologicalClosure ≤ D.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hs) D.isClosed_ker
  exact sub_eq_zero.mp (hc hv : D v = 0)

theorem regularEnergy_of_span (q : A ⊗[ℝ] Space P.menu.A)
    (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure) :
    RegularEnergy w a q :=
  fun l => consistent_of_span w a (h l)

end UniqueCFT.Report.Null.Resampling
end
