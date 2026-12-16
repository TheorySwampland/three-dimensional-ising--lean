module

public import UniqueCFT.Entropy.Planar.Projection
public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Entropy.Contact.SeamDensity
import Mathlib.Tactic.Ring

/-! The real bounded readings on a plane record act as self-adjoint
multipliers on the complex plane Hilbert space. They generate the full
complex multiplication algebra of that record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter
open scoped InnerProductSpace

variable {α : Type*} {m n r : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] {f g : α → ℝ}

namespace RecordBound

variable (hf : RecordBound μ m f)

def op : Space m μ →L[ℂ] Space m μ :=
  Planar.mul m μ (fun ω => (f ω : ℂ)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.measurable)
    (by
      obtain ⟨K,hK⟩ := hf.bound
      exact ⟨K, hK.mono fun _ h => by rwa [Complex.norm_real, Real.norm_eq_abs]⟩)

theorem op_ae (x : Space m μ) :
    (hf.op x).val =ᵐ[μ] fun ω => (f ω : ℂ) * x.val ω :=
  Planar.mul_ae _ _ _ _ _ _

theorem op_smul (x : Space m μ) :
    (hf.op x).val =ᵐ[μ] f • (x.val : α → ℂ) := by
  filter_upwards [hf.op_ae x] with ω h
  change _ = f ω • x.val ω
  rw [Complex.real_smul, h]

theorem selfAdjoint : IsSelfAdjoint hf.op := by
  change star hf.op = hf.op
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪(hf.op x).val, y.val⟫_ℂ = ⟪x.val, (hf.op y).val⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.op_ae x, hf.op_ae y] with ω hx hy
  rw [hx, hy, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem op_mul (hg : RecordBound μ m g) :
    hf.op * hg.op = (hf.mul hg).op := by
  apply operator_ext
  intro x
  filter_upwards [hf.op_ae (hg.op x), hg.op_ae x, (hf.mul hg).op_ae x] with ω ha hb hc
  refine ha.trans (Eq.trans ?_ hc.symm)
  rw [hb, Pi.mul_apply, Complex.ofReal_mul, mul_assoc]

theorem op_commute (hg : RecordBound μ m g) : Commute hf.op hg.op := by
  show hf.op * hg.op = hg.op * hf.op
  apply operator_ext
  intro x
  filter_upwards [hf.op_ae (hg.op x), hg.op_ae x, hg.op_ae (hf.op x), hf.op_ae x] with ω h₁ h₂ h₃ h₄
  exact h₁.trans (Eq.trans (by rw [h₂, h₄, mul_left_comm]) h₃.symm)

theorem op_one (h : RecordBound μ m (fun _ => 1)) : h.op = 1 := by
  apply operator_ext
  intro x
  filter_upwards [h.op_ae x] with ω he
  change _ = x.val ω
  simpa only [Complex.ofReal_one, one_mul] using he

theorem commutes_projection [IsFiniteMeasure μ] (hn : n ≤ m)
    (hfn : AEStronglyMeasurable[n] f μ) : Commute hf.op (projection μ hn) := by
  show hf.op * projection μ hn = projection μ hn * hf.op
  apply operator_ext
  intro x
  have hi := (Lp.memLp (hf.op x).val).integrable (by norm_num)
  have hm := (Lp.memLp x.val).integrable (by norm_num)
  refine (hf.op_smul _).trans (EventuallyEq.trans ?_
    ((projection_ae μ hn _).trans (condExp_congr_ae (hf.op_smul x))).symm)
  exact ((EventuallyEq.rfl (f := f)).smul (projection_ae μ hn x)).trans
    (condExp_smul_of_aestronglyMeasurable_left hfn (hi.congr (hf.op_smul x)) hm).symm

end RecordBound

variable (m n μ) in
/-- A family of local readings. Using real generators keeps the
self-adjointness and the conditioning formula explicit. -/
def readings :
    Operators (Space m μ) :=
  {T | ∃ (f : α → ℝ) (hf : RecordBound μ m f), AEStronglyMeasurable[n] f μ ∧ T = hf.op}

theorem readings_mono (hn : n ≤ r) : readings m n μ ⊆ readings m r μ := by
  rintro _ ⟨f, hf, hm, rfl⟩
  exact ⟨f, hf, hm.mono hn, rfl⟩

theorem readings_one : 1 ∈ readings m n μ :=
  let h : RecordBound μ m (fun _ => 1) :=
    ⟨aestronglyMeasurable_const, 1, Eventually.of_forall fun _ => abs_one.le⟩
  ⟨_, h, aestronglyMeasurable_const, (RecordBound.op_one h).symm⟩

theorem readings_selfAdjoint : ∀ x ∈ readings m n μ, IsSelfAdjoint x := by
  rintro _ ⟨_, hf, _, rfl⟩
  exact hf.selfAdjoint

theorem readings_commute : ∀ x ∈ readings m n μ, ∀ y ∈ readings m r μ, Commute x y := by
  rintro _ ⟨_, hf, _, rfl⟩ _ ⟨_, hg, _, rfl⟩
  exact hf.op_commute hg

theorem readings_mul : ∀ x ∈ readings m n μ, ∀ y ∈ readings m n μ,
    ∃ z ∈ readings m n μ, x * y = z := by
  rintro _ ⟨f, hf, hm, rfl⟩ _ ⟨g, hg, hn, rfl⟩
  exact ⟨_, ⟨_, hf.mul hg, hm.mul hn, rfl⟩, hf.op_mul hg⟩

end UniqueCFT.Entropy.Planar
end
