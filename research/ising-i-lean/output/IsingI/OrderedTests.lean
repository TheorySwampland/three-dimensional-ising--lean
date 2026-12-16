module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Ordered Euclidean tests for Wick rotation. Products supported in successive
positive time windows are flat at coincidences and rotate inside the forward tube. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction
open QFTModel.Ising3D

private theorem future_of_positive_time {d : ℕ} {v : Point d} (hpos : 0 < v 0)
    (hsp : ∀ i : Fin d, v i.succ = 0) : v ∈ openFutureCone d := by
  refine ⟨hpos, ?_⟩
  simp [square, metric, dotProduct, Fin.sum_univ_succ, hsp, Matrix.mulVec_diagonal]
  exact hpos.ne'

/-- Under Wick rotation the imaginary displacements have only a time component.
The first time and all consecutive differences are strictly positive. -/
theorem wickRotate_mem_forwardTube {d n : ℕ} {x : Config d n}
    (hx : x ∈ orderedPositiveTimeRegion d n) : wickRotate x ∈ forwardTube d n := by
  intro k
  dsimp only
  split
  · apply future_of_positive_time
    · simpa [wickRotate] using (hx k).1
    · intro i
      simp [wickRotate]
  · rename_i hk
    apply future_of_positive_time
    · have hlt : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ : Fin n) < k :=
        Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos)
      simpa [wickRotate] using sub_pos.mpr ((hx _).2 k hlt)
    · intro i
      simp [wickRotate]

/-- No coincidence can lie in the closed support, even for derivatives of the test. -/
theorem vanishesOnDiagonal_of_ordered {d n : ℕ} {f : Test d n}
    (hf : tsupport (f : Config d n → ℂ) ⊆ orderedPositiveTimeRegion d n) :
    VanishesOnDiagonal f := by
  rintro k x ⟨i, j, hij, hxy⟩
  apply Function.notMem_support.mp
  intro h
  have hx := hf (support_iteratedFDeriv_subset k h)
  have hmono : StrictMono (fun a => x a 0) := fun a b hab => (hx a).2 b hab
  exact hij (hmono.injective (congrFun hxy 0))

/-- A product supported in a box of compact time-ordered sets has closed
support inside that same box. This applies to both real and complex factors. -/
private theorem ordered_support {d n : ℕ} (K : Fin n → Set (Point d))
    (hc : ∀ i, IsCompact (K i))
    (hp : ∀ i x, x ∈ K i → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ K i → y ∈ K j → x 0 < y 0)
    (F : Config d n → ℂ) (hF : ∀ x, F x ≠ 0 → ∀ i, x i ∈ K i) :
    HasCompactSupport F ∧ tsupport F ⊆ orderedPositiveTimeRegion d n := by
  have hK : IsCompact {x : Config d n | ∀ i, x i ∈ K i} := isCompact_pi_infinite hc
  have hs : tsupport F ⊆ {x : Config d n | ∀ i, x i ∈ K i} :=
    closure_minimal (fun x hx => hF x hx) hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport F) hs, ?_⟩
  intro x hx i
  exact ⟨hp i _ (hs hx i), fun j hij => ho i j hij _ _ (hs hx i) (hs hx j)⟩

open scoped ContDiff in
/-- Construct the product as a flat joint Schwartz test. Use `Complex.ofRealCLM`
for real factors and `ContinuousLinearMap.id ℝ ℂ` for complex ones. -/
theorem exists_ordered_tensor {d n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : A →L[ℝ] ℂ) (f : Fin n → SchwartzMap (Point d) A)
    (hc : ∀ i, HasCompactSupport (f i : Point d → A))
    (hp : ∀ i x, x ∈ tsupport (f i : Point d → A) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point d → A) →
      y ∈ tsupport (f j : Point d → A) → x 0 < y 0) :
    ∃ F : ZeroTest d n, (∀ x, F.val x = ∏ i, L (f i (x i))) ∧
      HasCompactSupport (F.val : Config d n → ℂ) ∧
      ∀ x ∈ tsupport (F.val : Config d n → ℂ), wickRotate x ∈ forwardTube d n := by
  let G : Config d n → ℂ := fun x => ∏ i, L (f i (x i))
  have hsm : ContDiff ℝ ∞ G := by
    refine contDiff_prod (f := fun i (x : Config d n) => L (f i (x i))) fun i _ => ?_
    exact L.contDiff.comp ((f i).smooth'.comp (contDiff_apply ℝ (fun _ : Fin n => Point d) i))
  have hprod (x : Config d n) (hx : G x ≠ 0) (i : Fin n) :
      x i ∈ tsupport (f i : Point d → A) := by
    apply subset_closure
    intro hi
    exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
      ((congrArg L hi).trans (map_zero L))
  obtain ⟨hcomp, hord⟩ := ordered_support (fun i => tsupport (f i : Point d → A)) hc hp ho G hprod
  let t : Test d n := hcomp.toSchwartzMap hsm
  have hz : VanishesOnDiagonal t := vanishesOnDiagonal_of_ordered (f := t) hord
  exact ⟨⟨t, hz⟩, fun _ => rfl, hcomp, fun _ hx => wickRotate_mem_forwardTube (hord hx)⟩

/-- Apply the ordering criterion to the tensor supplied by the field moment law. -/
theorem ordered_tensor {n : ℕ} (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hp : ∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
      y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0)
    (F : Test 2 n) (hF : ∀ x, F x = (∏ i, f i (x i) : ℝ)) :
    VanishesOnDiagonal F ∧ HasCompactSupport (F : Config 2 n → ℂ) ∧
      ∀ x ∈ tsupport (F : Config 2 n → ℂ), wickRotate x ∈ forwardTube 2 n := by
  obtain ⟨t, ht, hcomp, htube⟩ := exists_ordered_tensor Complex.ofRealCLM f hc hp ho
  have heq : F = t.val := by
    apply SchwartzMap.ext
    intro x
    rw [hF, ht, Complex.ofReal_prod]
    rfl
  rw [heq]
  exact ⟨t.property, hcomp, htube⟩

/-- A nonnegative, nonzero smooth bump inside any nonempty open time window. -/
theorem exists_realTest_in_window {a b : ℝ} (hab : a < b) :
    ∃ f : RealTest, (f ≠ 0 ∧ ∀ x, 0 ≤ f x) ∧ HasCompactSupport (f : Point 2 → ℝ) ∧
      ∀ x ∈ tsupport (f : Point 2 → ℝ), x 0 ∈ Set.Ioo a b := by
  let c : Point 2 := fun _ => (a + b) / 2
  let p : ContDiffBump c := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  refine ⟨p.hasCompactSupport.toSchwartzMap p.contDiff, ⟨?_, p.nonneg'⟩, p.hasCompactSupport, ?_⟩
  · intro hz
    have he := congrArg (fun g : RealTest => g c) hz
    change p c = 0 at he
    exact zero_ne_one (he.symm.trans (p.one_of_mem_closedBall
      (Metric.mem_closedBall_self p.rIn_pos.le)))
  · intro x hx
    change x ∈ tsupport (p : Point 2 → ℝ) at hx
    rw [p.tsupport_eq] at hx
    have hdist := (dist_le_pi_dist x c 0).trans (Metric.mem_closedBall.mp hx)
    rw [Real.dist_eq] at hdist
    change |x 0 - (a + b) / 2| ≤ (b - a) / 4 at hdist
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    constructor <;> linarith

/-- Four disjoint positive time windows, in the original order of insertion. -/
theorem exists_ordered_tests :
    ∃ f : Fin 4 → RealTest, (∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) ∧
      (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) ∧
      (∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0) ∧
      ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
        y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0 := by
  choose f hpos hc hmem using fun i : Fin 4 =>
    exists_realTest_in_window (Nat.cast_lt.mpr (Nat.lt_succ_self i.val))
  refine ⟨f, hpos, hc, fun i x hx => lt_of_le_of_lt (Nat.cast_nonneg _) (hmem i x hx).1, ?_⟩
  intro i j hij x y hx hy
  have hle : ((i.val + 1 : ℕ) : ℝ) ≤ j.val := Nat.cast_le.mpr hij
  exact (hmem i x hx).2.trans_le hle |>.trans (hmem j y hy).1

end IsingI
end
