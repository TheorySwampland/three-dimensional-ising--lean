module

public import UniqueCFT.Lattice.PlaneTrace.Pair

/-!
# A planar tree of four disjoint subboxes

Each child keeps two fifths of the parent's radius, has the same
time center, and is separated from the other children by at least its
own radius. Equal weights preserve the total mass.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneTrace

open Filter MeasureTheory Metric QFTInfra.Foundation PlaneRemoval
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

abbrev Corner := Bool × Bool

theorem card_corner : Fintype.card Corner = 4 := by simp [Corner]

def offset (r : ℝ) (i : Bool) := if i then 3*r/5 else -(3*r/5)

def child (x : Point 2) (r : ℝ) (i : Corner) : Point 2 :=
  ![x 0, x 1 + offset r i.1, x 2 + offset r i.2]

def shrink : ℝ := 2/5

theorem shrink_pos : 0 < shrink := by norm_num [shrink]

theorem shrink_lt : shrink < 1 := by norm_num [shrink]

variable {r w : ℝ} {x : Point 2} {f : Corner → RealTest}

theorem child_dist (hr : 0 < r) (x : Point 2) (i : Corner) :
    dist (child x r i) x ≤ 3*r/5 := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro k
  fin_cases k <;> simp [child,offset,abs_le] <;> first | positivity | split_ifs <;> constructor <;> linarith

theorem child_separation (r : ℝ) (x : Point 2) {i j : Corner} (hij : i ≠ j) :
    3 * (shrink*r) ≤ dist (child x r i) (child x r j) := by
  have he (u : ℝ) (a b : Bool) (h : a ≠ b) :
      3 * (shrink*r) ≤ dist (u + offset r a) (u + offset r b) := by
    rw [Real.dist_eq,le_abs]
    cases a <;> cases b <;> simp [offset,shrink] at h ⊢ <;> first | left; linarith | right; linarith
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun e => hij (Prod.ext h e)
    exact (he (x 2) _ _ h').trans (dist_le_pi_dist (child x r i) (child x r j) 2)
  · exact (he (x 1) _ _ h).trans (dist_le_pi_dist (child x r i) (child x r j) 1)

/-- Unit mass in a box, with a possibly smaller time thickness. -/
structure Thin (g : RealTest) (x : Point 2) (r w : ℝ) : Prop where
  unit : IsUnitBumpAt g x r
  time : ∀ y : Point 2, g y ≠ 0 → dist (y 0) (x 0) ≤ w

def blend (f : Corner → RealTest) : RealTest := (1/4 : ℝ) • ∑ i, f i

theorem blend_apply (f : Corner → RealTest) (y : Point 2) :
    blend f y = (1/4 : ℝ) * ∑ i, f i y := by
  simp [blend]

theorem Thin.blend (hr : 0 < r) (h : ∀ i, Thin (f i) (child x r i) (shrink*r) w) :
    Thin (PlaneTrace.blend f) x r w := by
  have hi (y : Point 2) (hy : PlaneTrace.blend f y ≠ 0) : ∃ i, f i y ≠ 0 := by
    by_contra! hf
    exact hy (by simp [blend_apply,hf])
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact fun y => (blend_apply _ _).ge.trans' (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => (h i).unit.nonneg _))
  · simp_rw [blend_apply]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (f i).integrable)]
    simp only [(h _).unit.mass, Finset.sum_const, Finset.card_univ,card_corner,nsmul_eq_mul]
    norm_num
  · intro y hy
    obtain ⟨i,he⟩ := hi y hy
    have h₁ := mem_closedBall.mp ((h i).unit.support he)
    refine mem_closedBall.mpr ((dist_triangle _ (child x r i) _).trans ?_)
    unfold shrink at h₁
    linarith only [h₁,child_dist hr x i]
  · intro y hy
    obtain ⟨i,he⟩ := hi y hy
    exact (h i).time _ he

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem second_blend (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Corner → RealTest) :
    second μ (blend f) = (1/16 : ℝ) * ∑ i, ∑ j, joint μ (f i) (f j) := by
  have he (ω : TemperedField) :
      (ω (blend f)) ^ 2 = (1/16 : ℝ) * ∑ i, ∑ j, ω (f i) * ω (f j) := by
    rw [blend,map_smul,smul_eq_mul,map_sum,mul_pow,sq (∑ i, ω (f i)),Finset.sum_mul_sum]
    norm_num
  unfold second joint
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => pair_integrable hμ (f i) (f j)))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => pair_integrable hμ _ _)

theorem blend_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r)
    (h : ∀ i, Thin (f i) (child x r i) (shrink*r) w)
    {A : ℝ} (hb : ∀ i, second μ (f i) ≤ A) :
    second μ (blend f) ≤ A/4 + radial K (shrink*r) := by
  have hs := mul_pos shrink_pos hr
  have h' (i j : Corner) : joint μ (f i) (f j) ≤
      (if i = j then A else 0) + radial K (shrink*r) := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl,show joint μ (f i) (f i) = second μ (f i) by simp [joint,second,sq]]
      exact (hb i).trans (le_add_of_nonneg_right (TwoPoint.radial_pos hμ hK hs).le)
    rw [ite_eq_right he,zero_add]
    exact (joint_bounds hμ hK (h i).unit (h j).unit hs (child_separation r x he)).2
  rw [second_blend hμ]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => h' i j) (by norm_num : (0:ℝ) ≤ 1/16)) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,card_corner,nsmul_eq_mul,Nat.cast_ofNat]
  linarith

end UniqueCFT.PlaneTrace
end
