module

public import UniqueCFT.Field.Ordered.Wedge
public import UniqueCFT.Field.Spectrum.Minkowski
import IsingI.Cluster
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith

/-! A nonempty spacelike product patch at every degree. The cutoff
uses real one-point windows. Multiplication by this cutoff takes the
joint Schwartz space into the closed span of the ordered real words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Set Metric QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D

variable {n : ℕ}

namespace WedgeWord

def product (u : WedgeWord n) : Test 2 n :=
  SchwartzMap.productTensor fun i => SchwartzMap.postcompCLM Complex.ofRealCLM (u.f i)

theorem product_apply (u : WedgeWord n) (x : Config 2 n) :
    u.product x = ((∏ i, u.f i (x i) : ℝ) : ℂ) := by
  rw [product, SchwartzMap.productTensor_apply, Complex.ofReal_prod]
  rfl

def multiply (u : WedgeWord n) (f : Fin n → RealTest) : WedgeWord n where
  f i := SchwartzMap.smulLeftCLM ℝ (u.f i) (f i)
  compact i := (u.compact i).isCompact.of_isClosed_subset (isClosed_tsupport _)
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right)
  first i x hx := u.first i x ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hx).2)
  separated i j hij x hx y hy := u.separated i j hij x
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hx).2) y
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hy).2)

def cut (u : WedgeWord n) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.smulLeftCLM ℂ u.product

theorem cut_apply (u : WedgeWord n) (f : Test 2 n) (x : Config 2 n) :
    u.cut f x = u.product x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply u.product.hasTemperateGrowth f x

theorem cut_tensor (u : WedgeWord n) (f : Fin n → RealTest) (φ : Test 2 n)
    (hφ : ∀ x, φ x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    u.cut φ = (u.multiply f).product := by
  apply SchwartzMap.ext
  intro x
  rw [cut_apply, product_apply, product_apply, hφ, ← Complex.ofReal_mul,
    ← Finset.prod_mul_distrib]
  refine congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
  exact (SchwartzMap.smulLeftCLM_apply_apply (u.f i).hasTemperateGrowth (f i) (x i)).symm

private def center (i : Fin n) : Point 2 := ![0, 5 * ((i.val : ℝ) + 1), 0]

private theorem center_bounds {i : Fin n} {x : Point 2} (hx : x ∈ closedBall (center i) 1) :
    |x 0| ≤ 1 ∧ |x 1 - 5 * ((i.val : ℝ) + 1)| ≤ 1 := by
  have h := (dist_pi_le_iff zero_le_one).mp (mem_closedBall.mp hx)
  constructor
  · simpa [center, Real.dist_eq] using h 0
  · exact (Real.dist_eq _ _).symm.trans_le (h 1)

private theorem first_of_ball {i : Fin n} {x : Point 2} (hx : x ∈ closedBall (center i) 1) :
    rightWedge x := by
  obtain ⟨h, h'⟩ := center_bounds hx
  unfold rightWedge
  linarith only [h, (abs_le.mp h').1, Nat.cast_nonneg (α := ℝ) i.val]

private theorem separated_of_ball {i j : Fin n} (hij : i < j) {x y : Point 2}
    (hx : x ∈ closedBall (center i) 1) (hy : y ∈ closedBall (center j) 1) :
    rightWedge (y - x) := by
  obtain ⟨h, h'⟩ := center_bounds hx
  obtain ⟨k, k'⟩ := center_bounds hy
  have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
  change |y 0 - x 0| < y 1 - x 1
  linarith only [abs_sub (y 0) (x 0), h, k, (abs_le.mp h').2, (abs_le.mp k').1, he]

theorem exists_patch (n : ℕ) :
    ∃ (u : WedgeWord n) (x : Config 2 n), ∀ y ∈ ball x (1 / 2), u.product y = 1 := by
  let b (i : Fin n) : ContDiffBump (center i) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f (i : Fin n) : RealTest := (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  have hs (i : Fin n) : tsupport (⇑(f i)) ⊆ closedBall (center i) 1 := by
    change tsupport (⇑(b i)) ⊆ _
    rw [(b i).tsupport_eq]
  let u : WedgeWord n := ⟨f, fun i => (b i).hasCompactSupport,
    fun i _ hx => first_of_ball (hs i hx),
    fun i j hij _ hx _ hy => separated_of_ball hij (hs i hx) (hs j hy)⟩
  refine ⟨u, center, fun y hy => ?_⟩
  rw [product_apply, Complex.ofReal_eq_one]
  exact Finset.prod_eq_one fun i _ => (b i).one_of_mem_closedBall
    (mem_closedBall.mpr ((dist_le_pi_dist y center i).trans (mem_ball.mp hy).le))

end WedgeWord

namespace Spectrum.Wick.Pair

variable {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

def wedgeSpan (R : WightmanFamily 2) :=
  (Submodule.span ℂ (Set.range (fun u : Σ n, WedgeWord n => WedgeWord.vector R u.2))).topologicalClosure

theorem wedge_cut_mem (u : WedgeWord n) (φ : Test 2 n) :
    h.joint n (u.cut φ) ∈ wedgeSpan R := by
  let L := (h.joint n).comp u.cut
  let S := (wedgeSpan R).comap L.toLinearMap
  have hc : IsClosed (S : Set (Test 2 n)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  change φ ∈ S
  refine hc.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n φ)
  apply Submodule.span_le.mpr
  rintro ψ ⟨f, hf⟩
  change h.joint n (u.cut ψ) ∈ wedgeSpan R
  rw [u.cut_tensor f ψ hf, h.joint_ofFn _ _ (u.multiply f).product_apply]
  exact (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨⟨n, u.multiply f⟩, rfl⟩)

end Spectrum.Wick.Pair
end UniqueCFT.GNS
end
