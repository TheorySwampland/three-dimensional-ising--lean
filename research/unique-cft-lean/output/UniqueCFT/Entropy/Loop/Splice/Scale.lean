module

public import UniqueCFT.Entropy.Loop.Splice.Reserve
public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact change of lattice units for the clocks and plates. The
angular parameter and the ordering of the two circles are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Metric

variable (g : Bend) {N β ρ : ℝ}

def stretch (hn : 0 < N) : Bend where
  X := N*g.X
  Y := N*g.Y
  d := N*g.d
  δ := N*g.δ
  L := N*g.L
  pos := mul_pos hn g.pos
  thin := by linarith only [mul_le_mul_of_nonneg_left g.thin hn.le]
  wide := mul_pos hn g.wide
  high := mul_pos hn g.high
  short := by linarith only [mul_le_mul_of_nonneg_left g.short hn.le]
  length := by linarith only [mul_le_mul_of_nonneg_left g.length hn.le]
  T := N*g.T
  α := g.α
  span := by rw [g.span,mul_assoc]
  rise := by rw [g.rise,mul_assoc]
  total := mul_pos hn g.total
  sine := g.sine
  cosine := g.cosine
  narrow := by linarith only [mul_le_mul_of_nonneg_left g.narrow hn.le]
  flat := by linarith only [mul_le_mul_of_nonneg_left g.flat hn.le]
  buffer := by linarith only [mul_le_mul_of_nonneg_left g.buffer (sq_nonneg N)]

theorem Opening.stretch {g : Bend} (h : g.Opening β) (hn : 0 < N) :
    (g.stretch hn).Opening β := by
  refine ⟨h.positive,h.small,h.angle,?_⟩
  change 256*(N*g.d) ≤ N*g.T*β
  linarith only [mul_le_mul_of_nonneg_left h.gap hn.le]

theorem Reserve.stretch {g : Bend} (h : g.Reserve ρ) (hn : 0 < N) :
    (g.stretch hn).Reserve (N*ρ) := by
  refine ⟨mul_pos hn h.pos,?_⟩
  change N*ρ ≤ N*g.T/8
  linarith only [mul_le_mul_of_nonneg_left h.le hn.le]

theorem stretch_rev (hn : 0 < N) (z : ℂ) :
    (g.stretch hn).rev (N • z) = N • g.rev z := by
  apply Complex.ext <;> simp only [Layout.rev,stretch,Complex.smul_re,Complex.smul_im,
    smul_eq_mul] <;> ring

theorem radius_scale (hn : 0 < N) (z : ℂ) : radiusAt (N • z) = N * radiusAt z := by
  simp only [radiusAt,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  by_cases hy : z.im = 0
  · simp [hy]
  field_simp

theorem stretch_clock (hn : 0 < N) (z : ℂ) :
    (g.stretch hn).clock (N • z) = N * g.clock z := by
  have he : (g.stretch hn).slope (N • z) = N * g.slope z := by
    simp only [slope,stretch,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  simp only [clock,he,mul_nonneg_iff_of_pos_left hn,g.stretch_rev hn,radius_scale hn]
  split
  · rfl
  change N*g.T-N*radiusAt (g.rev z) = _
  rw [mul_sub]

theorem stretch_dist (hn : 0 < N) (z : ℂ) (r : ℝ) :
    dist (N • z) (pole (N*r)) = N*dist z (pole r) := by
  have he : pole (N*r) = N • pole r := by
    apply Complex.ext <;> simp [pole]
  rw [he,dist_smul₀,Real.norm_of_nonneg hn.le]

private theorem magnify_eq {U V : Set ℂ} (hn : 0 < N) (he : ∀ z, N • z ∈ V ↔ z ∈ U) :
    magnify N U = V := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (he w).mpr hw
  intro hz
  exact ⟨N⁻¹ • z,(he _).mp (by rwa [smul_inv_smul₀ hn.ne']),smul_inv_smul₀ hn.ne' _⟩

theorem stretch_active (hn : 0 < N) :
    magnify N g.active = (g.stretch hn).active := by
  apply magnify_eq hn
  intro z
  simp only [active,core,mem_ofPred_eq,mem_Ioo,mem_Icc,g.stretch_clock hn,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  simp only [stretch,←mul_neg,mul_div_assoc,
    show 7*(N*g.T) = N*(7*g.T) by ring, mul_pos_iff_of_pos_left hn,
    show N*z.im < 0 ↔ z.im < 0 by simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hn (b := z.im) (c := 0)),mul_lt_mul_iff_right₀ hn,mul_le_mul_iff_right₀ hn]

theorem stretch_filled_iff (hn : 0 < N) (ρ : ℝ) (z : ℂ) :
    N • z ∈ (g.stretch hn).filled (N*ρ) ↔ z ∈ g.filled ρ := by
  simp only [filled,plate,Layout.box,strip,mem_union,mem_ofPred_eq,mem_Ioo,mem_ball,
    g.stretch_rev hn,g.stretch_clock hn,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  simp only [stretch,show 7*(N*g.T) = N*(7*g.T) by ring, mul_div_assoc,
    show -4*(N*g.d) = N*(-4*g.d) by ring,show -2*(N*g.d) = N*(-2*g.d) by ring,
    show 6*(N*g.d) = N*(6*g.d) by ring,←mul_add,←mul_neg,stretch_dist hn,
    mul_pos_iff_of_pos_left hn,show N*z.im < 0 ↔ z.im < 0 by simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hn (b := z.im) (c := 0)),
    show N*z.re ≤ 0 ↔ z.re ≤ 0 by simpa only [mul_zero] using (mul_le_mul_iff_right₀ hn (b := z.re) (c := 0)),mul_lt_mul_iff_right₀ hn,mul_le_mul_iff_right₀ hn]

theorem stretch_filled (hn : 0 < N) (ρ : ℝ) :
    magnify N (g.filled ρ) = (g.stretch hn).filled (N*ρ) :=
  magnify_eq hn (g.stretch_filled_iff hn ρ)

theorem stretch_far (hn : 0 < N) (ρ : ℝ) :
    magnify N (g.flip (g.filled ρ)) = (g.stretch hn).flip ((g.stretch hn).filled (N*ρ)) := by
  apply magnify_eq hn
  intro z
  rw [Layout.flip,Layout.flip,mem_preimage,mem_preimage,g.stretch_rev hn,g.stretch_filled_iff hn]

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
