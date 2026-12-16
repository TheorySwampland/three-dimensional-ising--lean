module

public import UniqueCFT.Lattice.Report.Arc.RatioSpin
public import UniqueCFT.Lattice.Report.Null.Parity
public import UniqueCFT.Lattice.Report.Spatial.Table

/-! The average is a real endomorphism, so changing the coefficient
algebra also carries this particular representative to the next one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open QFTModel.Ising3D Null
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {H : Type} [Group H] [Fintype H] {D : Action H}
    (G : MenuAction D P.menu)

def tableAverage : Module.End ℝ (localized P.menu.A) :=
  (Fintype.card H : ℝ)⁻¹ • ∑ g : H, (D.reading G.act g).comp
    ((1/2 : ℝ) • (LinearMap.id + tableSpin P.menu.flip))

theorem tableAverage_apply (f : ↥(localized P.menu.A)) :
    G.tableAverage f = (Fintype.card H : ℝ)⁻¹ • ∑ g : H,
      D.reading G.act g ((1/2 : ℝ) • (f + tableSpin P.menu.flip f)) := by
  simp only [tableAverage,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.add_apply,LinearMap.id_apply]

theorem tableAverage_spin :
    (tableSpin P.menu.flip).comp G.tableAverage = G.tableAverage := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,tableAverage_apply,map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← G.reading_spin,map_smul,map_add,tableSpin_twice P.menu.involutive,add_comm]

theorem tableAverage_action (g : H) :
    (D.reading G.act g).comp G.tableAverage = G.tableAverage := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,tableAverage_apply,map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
  refine Subtype.ext (funext fun x => ?_)
  rw [D.reading_apply,D.reading_apply,D.reading_apply,← D.transport_mul]
  rfl

variable {A : Type} [CommRing A] [Algebra ℝ A]

theorem tableAverage_base (v : Arc.Local A P.menu.A) :
    G.tableAverage.baseChange A v = (Fintype.card H : ℝ)⁻¹ • ∑ g : H,
      (D.reading G.act g).baseChange A (Arc.spinAverage P.menu.flip v) := by
  let F := LinearMap.baseChangeHom ℝ A ↥(localized P.menu.A) ↥(localized P.menu.A)
  change F G.tableAverage v = _
  rw [tableAverage,map_smul,map_sum]
  simp only [F,LinearMap.baseChangeHom_apply,LinearMap.baseChange_comp,LinearMap.baseChange_smul,
    LinearMap.baseChange_add,LinearMap.baseChange_id,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,Arc.spinAverage]

theorem tableAverage_base_spin (v : Arc.Local A P.menu.A) :
    (tableSpin P.menu.flip).baseChange A (G.tableAverage.baseChange A v) =
      G.tableAverage.baseChange A v := by
  have h := congrArg (LinearMap.baseChange A) G.tableAverage_spin
  rw [LinearMap.baseChange_comp] at h
  exact LinearMap.congr_fun h _

theorem tableAverage_base_action (g : H) (v : Arc.Local A P.menu.A) :
    (D.reading G.act g).baseChange A (G.tableAverage.baseChange A v) =
      G.tableAverage.baseChange A v := by
  have h := congrArg (LinearMap.baseChange A) (G.tableAverage_action g)
  rw [LinearMap.baseChange_comp] at h
  exact LinearMap.congr_fun h _

end UniqueCFT.Report.Spatial.MenuAction
end
