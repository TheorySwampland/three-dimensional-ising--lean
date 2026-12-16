module

public import UniqueCFT.Lattice.Report.Polymer.Reality
public import UniqueCFT.Lattice.Report.Polymer.PrivateLaw

/-! To replace an arbitrary complete observation region by the local
posterior, cancel the reports outside the active box. The resulting
positive factor depends only on hidden cells outside that box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Frame

open QFTModel.Ising3D Filter MeasureTheory Mixing
open Seam (cell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {U : Finset Site} (F : Frame D s)

theorem mass_split (U : Finset Site) (b : Site → P.menu.A) (x : Cells P.menu.A s n) :
    F.system.mass U b (F.system.pins ∅ x) =
      F.fineMass U x * ∏ i ∈ U, (F.system.report i (x i).2).mass (b i) := by
  rw [Hidden.mass,fineMass,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with σ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change F.system.weight i (b i) (F.system.pins ∅ x i) σ = _
  erw [F.system.pins_fixed (Finset.notMem_empty i) x,Hidden.weight,Hidden.atom,finePoint,
    mul_right_comm]

theorem fineMass_pos (U : Finset Site) (x : Cells P.menu.A s n) :
    0 < F.fineMass U x := by
  have hp := F.system.mass_pos U (fun _ => a) (F.system.pins ∅ x)
  rw [F.mass_split] at hp
  exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun _ _ => (Law.positive _ _).le)

theorem report_value (i : Site) (x : Cells P.menu.A s n) :
    F.system.report i (x i).2 =
      D.rule.block n (D.gain (F.W.radial w a)) P.menu.mark (localTable i (x i)) := by
  change (((P.menu.rule F.Y.slot).update D.positive (D.gain (F.W.radial w a))
    P.menu.mark).compile (cell n i) a).law i (x i).2 = _
  rw [F.step.2,Formula.compile_at]
  rfl

def outerFactor (j : ℕ) (U : Finset Site) (b : Site → P.menu.A) (x : Cells P.menu.A s n) :=
  F.fineMass U x * F.priorFactor j b x / F.system.mass (box (j+3)) b (F.system.pins ∅ x)

theorem outerFactor_pos (j : ℕ) (U : Finset Site) (b : Site → P.menu.A)
    (x : Cells P.menu.A s n) : 0 < F.outerFactor j U b x :=
  div_pos (mul_pos (F.fineMass_pos _ _) (F.priorFactor_pos _ _ _)) (F.system.mass_pos _ _ _)

theorem outerFactor_mul (hU : box j ⊆ U) (b : Site → P.menu.A) (x : Cells P.menu.A s n) :
    F.outerFactor j U b x * (∏ i ∈ U \ box j, (F.system.report i (x i).2).mass (b i)) =
    F.system.mass U b (F.system.pins ∅ x) / F.system.mass (box (j+3)) b (F.system.pins ∅ x) := by
  rw [outerFactor,div_mul_eq_mul_div,mul_assoc,F.mass_split U,
    ← Finset.prod_sdiff hU,mul_comm (∏ i ∈ U \ box j, (F.system.report i (x i).2).mass (b i))]
  simp only [priorFactor,F.report_value]

theorem outerFactor_independent (hU : box (j+3) ⊆ U) (b : Site → P.menu.A)
    (x y : Cells P.menu.A s n) (he : ∀ i, i ∉ box j → x i = y i) :
    F.outerFactor j U b x = F.outerFactor j U b y := by
  have ho := Hidden.around_wall 0 j
  rw [around_origin,around_origin] at ho
  have h : box j ⊆ box (j+3) := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))
  have hk : box j ∪ (box (j+1) \ box j) ⊆ box (j+3) :=
    Finset.union_subset h (Finset.sdiff_subset.trans (fun _ hi =>
      mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))))
  have hr := F.system.independent_ratio ho (hk.trans hU) hk b x y he
  simp only [Hidden.density,← Complex.ofReal_div,Complex.ofReal_inj] at hr
  have hh : (∏ i ∈ U \ box j, (F.system.report i (x i).2).mass (b i)) =
      ∏ i ∈ U \ box j, (F.system.report i (y i).2).mass (b i) :=
    Finset.prod_congr rfl fun i hi => by rw [he i (Finset.mem_sdiff.mp hi).2]
  apply mul_right_cancel₀ (show (∏ i ∈ U \ box j, (F.system.report i (x i).2).mass (b i)) ≠ 0 from
    (Finset.prod_pos fun _ _ => Law.positive _ _).ne')
  rw [F.outerFactor_mul (h.trans hU),hh,F.outerFactor_mul (h.trans hU),hr]

end UniqueCFT.Report.Polymer.Frame
end
