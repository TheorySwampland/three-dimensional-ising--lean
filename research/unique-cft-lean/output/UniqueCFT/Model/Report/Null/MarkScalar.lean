module

public import UniqueCFT.Model.Report.Null.MarkSection
public import UniqueCFT.Conformal.Radial.ScalarLevel

/-! The base form at unit separation on the symmetric level-three
space is the physical inner product itself. In particular it is
nondegenerate without a choice of normalized basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory
open Report Report.Lift
open Rigidity.Profile (field)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {x : Points} {b : ℕ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def kernel33 (b : ℕ) (x : Points) (u v : scalarLevel hμ hcf) : ℝ :=
  field b (scaled b (sectionPair hμ hcf h hL u.val v.val)) [] x

theorem kernel33_eq (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) (u v : scalarLevel hμ hcf) :
    kernel33 hμ hcf h hL b x u v = ⟪u,v⟫ / (gap x)^6 :=
  section_kernel hμ hcf h hL u.property.1 u.property.2 v.property.1 v.property.2 hb hx

theorem kernel33_unit (hb : 2 ≤ b) (hx : gap x = 1) (u v : scalarLevel hμ hcf) :
    kernel33 hμ hcf h hL b x u v = ⟪u,v⟫ := by
  have hn : point x 1 ≠ point x 0 := by
    intro he
    simp [gap,he,radius] at hx
  rw [kernel33_eq hμ hcf h hL hb hn,hx,one_pow,div_one]

theorem kernel33_positive (hb : 2 ≤ b) (hx : gap x = 1) {u : scalarLevel hμ hcf}
    (hu : u ≠ 0) : 0 < kernel33 hμ hcf h hL b x u u := by
  rw [kernel33_unit hμ hcf h hL hb hx,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu)

end UniqueCFT.Radial.Mark
end
