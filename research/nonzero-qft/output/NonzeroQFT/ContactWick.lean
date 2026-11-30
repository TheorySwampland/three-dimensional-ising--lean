module

public import NonzeroQFT.ContactWickEstimate
public import NonzeroQFT.ContactWickPointwise
public import NonzeroQFT.ContactWickRadius
public import NonzeroQFT.ContactWickSubset
public import NonzeroQFT.ContactWickTensor
public import NonzeroQFT.ContactWickUnion
public import NonzeroQFT.OddMoment
public import NonzeroQFT.WickBox

/-! Uniform exclusion of all collision diagonals on compact sets of insertions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT Filter
open scoped Classical Topology

/-- The absolute mass of the even-order lattice correlation on any compact set of
tuples having a close pair is controlled by the two-point contact costs. -/
private theorem compactEvenContact_le (ν : CriticalState) (hw : HasSpinWickBound ν.val)
    {N : ℕ} (hN : 0 < N) (R m k : ℕ) (A : Finset (Fin (k*2) → Site))
    (hA : ∀ z ∈ A, (∀ i, z i ∈ box (R*N)) ∧
      hasNearPair (fun x y : Site => y-x ∈ box m) z) :
    let q := fun x y : ↥(box (R*N)) => contactKernel ν N x.val y.val
    let near := fun x y : ↥(box (R*N)) => y.val-x.val ∈ box m
    let I := Fin k × Fin 2
    (∑ z ∈ A, ‖cutoffSpinCorrelation ν.val selectionProbe (N : ℝ)⁻¹ z‖) ≤
      (((2:ℝ)^k * k.factorial)⁻¹ * Fintype.card (Equiv.Perm I) * (Fintype.card I : ℝ)^2) *
        (max (samePairMass q near) (crossPairMass q near) * (max 1 (pairMass q))^k) := by
  let I := Fin k × Fin 2
  let V := ↥(box (R*N))
  let e : I ≃ Fin (k*2) := finProdFinEquiv
  let near (x y : V) := y.val-x.val ∈ box m
  let q (x y : V) := contactKernel ν N x.val y.val
  let W (z : Fin (k*2) → Site) := ‖cutoffSpinCorrelation ν.val selectionProbe (N : ℝ)⁻¹ z‖
  let w (z : I → V) := ∏ i : Fin k, q (z (i,0)) (z (i,1))
  have hq (x y : V) : 0 ≤ q x y := contactKernel_nonneg ν N x.val y.val
  have hn : 0 ≤ samePairMass q near := by
    unfold samePairMass
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs <;> first | exact hq x y | exact le_rfl
  calc
    _ ≤ ∑ z : Fin (k*2) → V, if hasNearPair near z then W (fun i => (z i).val) else 0 :=
      sum_le_compact_near_sum _ A _ W (fun z => norm_nonneg _) hA
    _ = ∑ z : I → V, if hasNearPair near z then W (fun i => (z (e.symm i)).val) else 0 :=
      sum_near_reindex e near _
    _ ≤ _ := by
      apply sum_near_le_of_wick near w _ (fun z => Finset.prod_nonneg (fun _ _ => hq _ _))
        (mul_nonneg (hn.trans (le_max_left ..)) (pow_nonneg (zero_le_one.trans (le_max_left ..)) _))
        (by positivity)
      · intro z
        exact hw.norm_cutoff_le_contactKernel hN k (fun i => (z i).val)
      · intro i j hij
        exact sum_near_pair_products_le q hq (fun x y => contactKernel_comm ν N x.val y.val)
          near hij

/-- A common, vanishing modulus for the inner susceptibility ratio makes the
absolute mass near any collision diagonal uniformly small on compact sets. -/
theorem HasFreeBoxWickBound.compactContactExclusion_of_rate (hw : HasFreeBoxWickBound criticalBeta)
    (ν : CriticalState) (N : ℕ → ℕ) (hNpos : ∀ j, 0 < N j) (hNtop : Tendsto N atTop atTop)
    (rate : ℝ → ℝ) (hmono : Monotone rate) (hzero : rate 0 = 0) (hcont : ContinuousAt rate 0)
    (hrecord : ∀ j r : ℕ, 0 < r → r ≤ N j →
      boxSusceptibility ν r / boxSusceptibility ν (N j) ≤ rate ((r : ℝ)/(N j)))
    (n R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ A : Finset (Fin n → Site),
      (∀ z ∈ A, (∀ i, ‖latticePoint (N j : ℝ)⁻¹ (z i)‖ ≤ (R : ℝ)) ∧
        ∃ i l, i ≠ l ∧ dist (latticePoint (N j : ℝ)⁻¹ (z i))
          (latticePoint (N j : ℝ)⁻¹ (z l)) ≤ δ) →
      (∑ z ∈ A, ‖cutoffSpinCorrelation ν.val selectionProbe (N j : ℝ)⁻¹ z‖) < ε := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    rw [show n = k*2 by omega]
    let I := Fin k × Fin 2
    let F : ℝ := ((2:ℝ)^k * k.factorial)⁻¹ * Fintype.card (Equiv.Perm I) * (Fintype.card I : ℝ)^2
    have hF : 0 ≤ F := by dsimp [F]; positivity
    obtain ⟨D, _, hcost⟩ := ν.exists_contactWick_cost_of_rate R k rate hmono (hzero.symm.le)
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, (F * D) * max t (rate t) < ε := by
      have hc : ContinuousAt (fun t : ℝ => (F * D) * max t (rate t)) 0 :=
        continuousAt_const.mul (continuousAt_id.max hcont)
      exact hc.eventually_lt continuousAt_const (by simpa [hzero] using hε)
    obtain ⟨r, hr, hnear0⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
    obtain ⟨δ, hδ, _, hm⟩ := eventually_contactRadius_bound hNtop zero_le_one hr
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hm] with j hj
    intro A hA
    let m := ⌊δ * (N j : ℝ)⌋₊
    have hbox (z) (hz : z ∈ A) := fun i => mem_box_mul_of_latticePoint_norm_le
      (hNpos j) ((hA z hz).1 i)
    have hnear (z) (hz : z ∈ A) : hasNearPair (fun x y : Site => y - x ∈ box m) z := by
      obtain ⟨i,l,hil,hd⟩ := (hA z hz).2
      exact ⟨i,l,hil,sub_mem_box_of_latticePoint_dist_le (hNpos j) hd⟩
    have hmass := compactEvenContact_le ν (hw.hasSpinWickBound ν.property) (hNpos j) R m k A
      (fun z hz => ⟨hbox z hz, hnear z hz⟩)
    apply lt_of_le_of_lt (hmass.trans (mul_le_mul_of_nonneg_left
      (hcost (N j) (hNpos j) m hj.1 (hrecord j)) hF))
    have ht : ((m : ℝ) + 1) / (N j : ℝ) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      simpa only [one_mul, m] using hj.2
    simpa only [F, I, m, mul_assoc] using hnear0 _ ht
  · refine ⟨1, one_pos, Eventually.of_forall fun j A _ => ?_⟩
    simpa only [cutoffSpinCorrelation, spinTupleMoment_eq_zero_of_odd ν hodd, mul_zero, norm_zero,
      Finset.sum_const_zero] using hε

/-- For every fixed order, the absolute mass of the cutoff spin correlations on a
compact set near any collision diagonal is uniformly small along susceptibility records.
The estimate applies to every finite family of ordered tuples, including repeated sites. -/
theorem HasFreeBoxWickBound.compactContactExclusion (hw : HasFreeBoxWickBound criticalBeta)
    (ν : CriticalState) (N : ℕ → ℕ) (hNpos : ∀ j, 0 < N j) (hNtop : Tendsto N atTop atTop)
    (hrecord : ∀ j r : ℕ, 0 < r → r ≤ N j →
      boxSusceptibility ν r / boxSusceptibility ν (N j) ≤ (r : ℝ)/(N j))
    (n R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ A : Finset (Fin n → Site),
      (∀ z ∈ A, (∀ i, ‖latticePoint (N j : ℝ)⁻¹ (z i)‖ ≤ (R : ℝ)) ∧
        ∃ i l, i ≠ l ∧ dist (latticePoint (N j : ℝ)⁻¹ (z i))
          (latticePoint (N j : ℝ)⁻¹ (z l)) ≤ δ) →
      (∑ z ∈ A, ‖cutoffSpinCorrelation ν.val selectionProbe (N j : ℝ)⁻¹ z‖) < ε :=
  hw.compactContactExclusion_of_rate ν N hNpos hNtop id monotone_id rfl continuousAt_id hrecord n R hε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
