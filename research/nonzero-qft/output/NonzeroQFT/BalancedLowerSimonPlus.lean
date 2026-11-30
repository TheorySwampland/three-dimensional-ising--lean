module

public import NonzeroQFT.BalancedLowerSimonGhostGeometry
public import NonzeroQFT.BalancedLowerSimonNormalize
public import NonzeroQFT.BalancedLowerSimonPlusComparison
public import NonzeroQFT.BalancedLowerThreshold

/-! The finite Simon inequality in the comparator's plus-boundary box and
its consequence at the onset of positive plus magnetization. The boundary
mass uses the normalization in [Duminil-Copin and Tassion, §2.2](https://arxiv.org/html/1502.03050v3#S2.SS2). -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

private theorem zero_mem_box (r : ℕ) : (0 : Site) ∈ box r := by
  simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg r)]

private theorem expectation_map_edges {V E E' : Type*} [Fintype V] [DecidableEq V]
    (e : E ↪ E') (S : Finset E) (term : E' → V → ℕ) (β : ℝ) (p : V → ℕ) :
    FiniteSpin.expectation (S.map e) term (fun _ => β) p =
      FiniteSpin.expectation S (fun b => term (e b)) (fun _ => β) p := by
  simp only [FiniteSpin.expectation, FiniteSpin.numerator, FiniteSpin.boltzmann, Finset.sum_map]

/-- An inner cube cuts every path from the origin to the exterior plus spins.
The outgoing endpoint of an inner crossing admits a translated plus box of
radius `r`, giving a finite-volume contraction with the exact Simon mass. -/
theorem boxExpectation_plus_simon_le {β : ℝ} (hβ : 0 ≤ β) (n r : ℕ) :
    boxExpectation (r + (n + 1)) β .plus (fun σ => localSpin .plus σ 0) ≤
      simonBoxMass (Real.tanh β) β n *
        boxExpectation r β .plus (fun σ => localSpin .plus σ 0) := by
  classical
  let R := r + (n + 1)
  let W := ghostInnerVertices n R 0
  let E := ↥(plusGhostBonds R)
  let emb : E ↪ BoxBond := ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset E := Finset.univ
  let left (b : E) := ghostLeft R b.val
  let right (b : E) := ghostRight R b.val
  let S := FiniteSpin.innerEdges left right W T
  let C := FiniteSpin.crossingEdges left right W T
  let a := ghostVertex R 0
  have hMap : ∀ x ∈ box n, x + (0 : Site) ∈ box R := by
    intro x hx
    have hrad : n + (r + 1) = R := by dsimp [R]; omega
    simpa only [hrad] using add_mem_box_add hx (zero_mem_box (r + 1))
  have ha : a ∈ W := (ghostVertex_mem_innerVertices hMap 0).2 (by simp [zero_mem_box])
  have hz : (none : Option ↥(box R)) ∉ W := ghost_none_not_mem_innerVertices n R 0
  have hT : T.map emb = plusGhostBonds R := by
    ext b
    constructor
    · intro hb
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hb
      exact c.property
    · intro hb
      exact Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
  have hS : S.map emb = ghostInnerBonds n R 0 := by
    ext b
    constructor
    · intro hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_filter.mpr ⟨c.property, (Finset.mem_filter.mp hc).2⟩
    · intro hb
      obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hC : C.map emb = ghostCrossingBonds n R 0 := by
    have hiff (b : BoxBond) :
        b ∈ ghostCrossingBonds n R 0 ↔ b ∈ plusGhostBonds R ∧
          ¬ (ghostLeft R b ∈ W ↔ ghostRight R b ∈ W) := by
      rw [mem_ghostCrossingBonds_iff_vertices hMap]
      tauto
    ext b
    constructor
    · intro hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      exact (hiff _).mpr ⟨c.property, (Finset.mem_filter.mp hc).2⟩
    · intro hb
      obtain ⟨hb, he⟩ := (hiff _).mp hb
      exact Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hfull (p : Option ↥(box R) → ℕ) :
      FiniteSpin.expectation T (FiniteSpin.edgeExponents left right) (fun _ => β) p =
        FiniteSpin.expectation (plusGhostBonds R) (ghostTerm R) (fun _ => β) p := by
    rw [← hT, expectation_map_edges]
    rfl
  have hinner (p : Option ↥(box R) → ℕ) :
      FiniteSpin.expectation S (FiniteSpin.edgeExponents left right) (fun _ => β) p =
        FiniteSpin.expectation (ghostInnerBonds n R 0) (ghostTerm R) (fun _ => β) p := by
    rw [← hS, expectation_map_edges]
    rfl
  let U (x : Site) := boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x)
  let M (s : ℕ) (x : Site) := boxExpectation s β .plus (fun σ => localSpin .plus σ x)
  have hplus (x : Site) (hx : x ∈ box R) :
      FiniteSpin.expectation (plusGhostBonds R) (ghostTerm R) (fun _ => β)
        (Pi.single (ghostVertex R x) 1 + Pi.single none 1) = M R x := by
    simpa only [ghostVertex_of_mem hx, M] using expectation_plusGhostBonds_eq β hx
  have hfree (x : Site) (hx : x ∈ box n) :
      FiniteSpin.expectation (ghostInnerBonds n R 0) (ghostTerm R) (fun _ => β)
        (Pi.single (ghostVertex R 0) 1 + Pi.single (ghostVertex R x) 1) = U x := by
    simpa only [add_zero] using expectation_ghostInnerBonds_eq β hMap (zero_mem_box n) hx
  have hnonneg (x : Site) (hx : x ∈ box n) : 0 ≤ U x := by
    rw [← hfree x hx]
    exact div_nonneg (FiniteSpin.numerator_nonneg _ _ _ (fun _ _ => hβ) _)
      (FiniteSpin.partition_pos _ _ _).le
  have hq : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos _).le
  have hsimon := FiniteSpin.expectation_pair_simon_le left right W T hβ ha hz
  change M R 0 ≤ simonBoxMass (Real.tanh β) β n * M r 0
  rw [hfull, hplus 0 (zero_mem_box R)] at hsimon
  apply hsimon.trans
  calc
    _ ≤ Real.tanh β * ∑ b ∈ C, U (ghostCrossingInside n 0 b.val) * M r 0 := by
      apply mul_le_mul_of_nonneg_left _ hq
      apply Finset.sum_le_sum
      intro b hb
      have hb' : b.val ∈ ghostCrossingBonds n R 0 := by
        rw [← hC]
        exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
      let x := ghostCrossingInside n 0 b.val
      let y := ghostCrossingOutside n 0 b.val
      have hx : x ∈ box n := ghostCrossingInside_mem hb'
      have hy : y ∈ box (n + 1) := ghostCrossingOutside_mem_succ hb'
      have hyR : y ∈ box R := by
        simpa only [zero_add] using add_mem_box_add (zero_mem_box r) hy
      have hxi : FiniteSpin.crossingInside left right W b = ghostVertex R x := by
        simpa only [add_zero, FiniteSpin.crossingInside, left, right, W, x] using
          (ghostCrossingInside_vertex (b := b.val) hMap).symm
      have hyo : FiniteSpin.crossingOutside left right W b = ghostVertex R y := by
        simpa only [add_zero, FiniteSpin.crossingOutside, left, right, W, y] using
          (ghostCrossingOutside_vertex (b := b.val) hMap).symm
      rw [hinner, hfull, hxi, hyo, hfree x hx, hplus y hyR]
      apply mul_le_mul_of_nonneg_left _ (hnonneg x hx)
      simpa only [zero_add] using boxExpectation_plus_shift_le hβ y
        (fun t ht => add_mem_box_add ht hy) (zero_mem_box r)
    _ = _ := by
      simp_rw [← Finset.sum_mul]
      rw [← mul_assoc, simonBoxMass_eq_sum_boundaryEdges]
      congr 2
      calc
        _ = ∑ b ∈ C.map emb, U (ghostCrossingInside n 0 b) := by rw [Finset.sum_map]; rfl
        _ = _ := by rw [hC, sum_ghostCrossingBonds_eq_sum_signedBoundaryEdges hMap U]

/-- A positive ordered phase gives the critical Simon bound in the comparator
using its own plus magnetization to locate the critical inverse temperature. -/
theorem one_le_simonBoxMass_critical_of_positive_plus_phase
    (hphase : ∃ β : ℝ, 0 ≤ β ∧ ∃ m > (0 : ℝ),
      Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m))
    (n : ℕ) : 1 ≤ simonBoxMass (Real.tanh criticalBeta) criticalBeta n := by
  refine one_le_simonBoxMass_critical_of_plus_contraction (edgeFactor := Real.tanh) ?_ hphase n ?_
  · rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  · intro β hβ
    exact Eventually.of_forall (boxExpectation_plus_simon_le hβ n)

/-- Absolute linear susceptibility growth once the positive ordered phase exists. -/
theorem boxSusceptibility_linear_lower_of_positive_plus_phase (ν : CriticalState)
    (hphase : ∃ β : ℝ, 0 ≤ β ∧ ∃ m > (0 : ℝ),
      Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m))
    (n : ℕ) : (n : ℝ) / 6 ≤ boxSusceptibility ν n :=
  boxSusceptibility_linear_lower_of_critical_simonMass ν
    (fun r _ => one_le_simonBoxMass_critical_of_positive_plus_phase hphase r) n

end ConstructiveQFT.Model.Ising3D.ScalingLimit
