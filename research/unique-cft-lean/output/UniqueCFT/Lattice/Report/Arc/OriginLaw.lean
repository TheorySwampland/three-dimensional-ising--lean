module

public import UniqueCFT.Lattice.Report.Arc.Output.Relabel
public import UniqueCFT.Lattice.Report.Arc.CenterLaw
public import UniqueCFT.Lattice.Report.Arc.Wide.Taylor
public import UniqueCFT.Lattice.Report.Arc.ExpEvaluation

/-! One logarithmic output ratio determines the actual conditional
mass ratios in every box via the ordered energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Output

open QFTModel.Ising3D Null Radial Instrument
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {b : Base A} {n : ℕ} {w : Weight} {a : Y}
    {q u : A ⊗[ℝ] Space Y} {T : Reading b n Y} {F : (Site → Y) → A}

theorem mass_change (b : Base A) (w : Weight) (a : Y) (u : A ⊗[ℝ] Space Y)
    (m : ℕ) (x : Site → Y) (v z : Resampling.Word Y m) :
    Resampling.mass b w a u m x v = Resampling.mass b w a u m x z *
      expRing b (Resampling.energy w a u m x v - Resampling.energy w a u m x z) := by
  let d := Wide.factor b w a u m x
  have he (r : Resampling.Word Y m) :
      expRing b (Resampling.energy w a u m x r) = d * Resampling.mass b w a u m x r := by
    have hh := Wide.taylor_score b w a u m x r
    rw [taylor_expRing b u ((score w x r (fun _ => a)).analyticAt _),taylor_ev] at hh
    exact hh
  have hd : IsUnit d := by
    refine IsUnit.of_mul_eq_one (Resampling.mass b w a u m x z *
      expRing b (-Resampling.energy w a u m x z)) ?_
    rw [←mul_assoc,←he,←expRing_add,add_neg_cancel,expRing_zero]
  apply hd.mul_right_inj.mp
  rw [←mul_assoc,←he,←he,←expRing_add,add_comm,sub_add_cancel]

theorem Origin.cell (h : Origin w a q T F) (hs : Posterior.Solved w a q T)
    (hq : Resampling.RegularEnergy w a q) (hu : Resampling.RegularEnergy w a u)
    (hr : Coordinates w u F) (ho : Odd n) :
    Posterior.CellLaw w a q u T := by
  intro m x v i c
  let y := Projection.shift i.val (overwrite (box m) x v)
  have hy : y 0 = v i := by simp [y,Projection.shift]
  have hf (d : Y) : Allowed.evaluation i.val (overwrite (box m) x v) d =
      Function.update y 0 d := by
    unfold Allowed.evaluation y Projection.shift
    exact congrArg (fun z => Function.update z 0 d) (funext fun j =>
      congrArg (overwrite (box m) x v) (add_comm j i.val))
  have he : Resampling.energy w a u m x (Function.update v i c) -
      Resampling.energy w a u m x v = F (Function.update y 0 c) - F y := by
    apply (Module.finBasis ℝ A).ext_elem
    intro j
    let l := (Module.finBasis ℝ A).coord j
    change l (Resampling.energy w a u m x (Function.update v i c) -
      Resampling.energy w a u m x v) = l (F (Function.update y 0 c) - F y)
    rw [map_sub,map_sub,Resampling.energy_apply,Resampling.energy_apply,hu l x v i c,
      hf,hf,←hy,Function.update_eq_self,hr,hr]
  rw [mass_change b w a u m x _ v,he,h,hy,←Posterior.single_shift T i.val,←hs.shift hq ho,
    shiftA_eval]

end UniqueCFT.Report.Arc.Output
end
