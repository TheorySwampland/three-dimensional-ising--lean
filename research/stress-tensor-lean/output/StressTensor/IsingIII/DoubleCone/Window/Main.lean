module

public import StressTensor.IsingIII.DoubleCone.Window.Transport

/-! Weighted changes of local test functions commute with linear operations.
Opposite chart maps with reciprocal weights give a two-sided transport. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Window

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

variable {O P : Set (Point 2)} {g j : Point 2 → Point 2}
    {a b : Point 2 → ℝ} {f k : RealTest}

/-- The scalar transport exists directly from the chart hypotheses. -/
theorem exists_push (ho : IsOpen O) (hp : IsOpen P) (hg : Set.MapsTo g O P)
    (hj : Set.MapsTo j P O) (hl : Set.LeftInvOn j g O) (hr : Set.LeftInvOn g j P)
    (hc : ContinuousOn g O) (hd : ContDiffOn ℝ ∞ j P)
    (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) :
    ∃ F : RealTest, Local P F ∧ ∀ y ∈ P, F y = a y * f (j y) :=
  ((Transport.mk ho hp hg hj hl hr hc hd).exists_push ha hf).exists

namespace Transport

variable (t : Transport O P g j)

/-- Smoothness of both maps also allows transport in the reverse direction. -/
theorem reverse (t : Transport O P g j) (hg : ContDiffOn ℝ ∞ g O) : Transport P O j g :=
  ⟨t.openTarget, t.openSource, t.invMaps, t.maps, t.right, t.left, t.smoothInv.continuousOn, hg⟩

theorem push_add (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) (hk : Local O k) :
    t.push ha (hf.add hk) = t.push ha hf + t.push ha hk := by
  refine (t.push_local ha (hf.add hk)).ext ((t.push_local ha hf).add (t.push_local ha hk)) ?_
  intro y hy
  rw [add_apply, t.push_apply ha (hf.add hk) hy, t.push_apply ha hf hy,
    t.push_apply ha hk hy, add_apply, mul_add]

theorem push_smul (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) (c : ℝ) :
    t.push ha (hf.smul c) = c • t.push ha hf := by
  refine (t.push_local ha (hf.smul c)).ext ((t.push_local ha hf).smul c) ?_
  intro y hy
  rw [smul_apply, t.push_apply ha (hf.smul c) hy, t.push_apply ha hf hy, smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem push_sum (ha : ContDiffOn ℝ ∞ a P) {ι : Type*} [Fintype ι]
    {F : ι → RealTest} (hF : ∀ i, Local O (F i)) :
    t.push ha (Local.univ_sum hF) = ∑ i, t.push ha (hF i) := by
  refine (t.push_local ha (Local.univ_sum hF)).ext (Local.univ_sum fun i => t.push_local ha (hF i)) ?_
  intro y hy
  rw [t.push_apply ha (Local.univ_sum hF) hy, sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (t.push_apply ha (hF i) hy).symm

theorem push_roundtrip (u : Transport P O j g) (ha : ContDiffOn ℝ ∞ a P)
    (hb : ContDiffOn ℝ ∞ b O) (he : ∀ x ∈ O, b x * a (g x) = 1) (hf : Local O f) :
    u.push hb (t.push_local ha hf) = f := by
  refine (u.push_local hb (t.push_local ha hf)).ext hf ?_
  intro x hx
  rw [u.push_apply hb (t.push_local ha hf) hx, t.push_image ha hf hx, ← mul_assoc, he x hx, one_mul]

end Transport

end StressTensor.IsingIII.DoubleCone.Window
end
