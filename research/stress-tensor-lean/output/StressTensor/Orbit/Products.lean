module

public import StressTensor.Orbit.SmoothPower
public import StressTensor.Orbit.Budget
public import StressTensor.Orbit.Loading

/-! Products of smoothed mirror windows have bounded second moments
along the tail of every smoothing sequence, even on overlapping supports.
Their common limit can therefore be tested by bounded measurable functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation StressTensor.Cone
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel}
    {R B δ : ℝ} {f : Point 2 → ℝ} {d : Fin 4}

theorem measurable_smoothSum (r : Seed) (t : ℝ) (ht : 0 < t) (d : Fin 4) (R : ℝ)
    (hf : Measurable f) : Measurable (smoothSum r t ht d R f) :=
  Finset.measurable_sum _ fun i _ => measurable_smooth r t ht i (op i d) R hf

theorem smoothSum_moments
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (r : Seed) (hw : Window d R f) (k : ℕ)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0)) :
    BoundedMean μ.toMeasure (fun n ω => |smoothSum r (s n) (hs n) d R f ω| ^ (2^k*2 : ℕ)) := by
  obtain ⟨B,_,hb⟩ := hw.bound
  obtain ⟨δ,hδ,hg⟩ := hw.gap
  let P n := floorGrid (w.limit.1.1 n)
  let X (g : Fin 4) n := smooth r (s n) (hs n) g (op g d) R f
  refine BoundedMean.sum_power (F := X) (fun g n =>
    measurable_smooth r (s n) (hs n) _ _ R hw.continuous.measurable) ?_
  intro g
  have hne : g ≠ op g d := by
    intro he
    apply hw.nonzero
    have he' := congrArg (op g) he
    simpa only [op_self,← op_assoc,zero_op] using he'.symm
  have hpair : PairGap g (op g d) f δ := fun x y hx hy => hg _ _ hx hy _ _ hne
  obtain ⟨M,hM⟩ := smooth_power_bound w hK P r hw.positive hw.continuous.measurable hb
    hδ hpair k
  refine ⟨M,?_⟩
  filter_upwards [hl.eventually_le_const (show 0 < min 1 (δ/4) by positivity)] with n hn
  simp only [pow_mul,← abs_pow,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  exact hM _ (hs n) hn

theorem smoothSum_products
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (r : Seed) {k : ℕ} {d : Fin k → Fin 4} {f : Fin k → Point 2 → ℝ}
    (hw : ∀ i, Window (d i) R (f i))
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0)) :
    BoundedMean μ.toMeasure
      (fun n ω => (∏ i, smoothSum r (s n) (hs n) (d i) R (f i) ω)^2) := by
  refine BoundedMean.product_square
    (fun i n => measurable_smoothSum r (s n) (hs n) (d i) R (hw i).continuous.measurable)
    (fun i => smoothSum_moments w hK r (hw i) k s hs hl) ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self.le

theorem products (w : Transfer.Realization ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (r : Seed) : Products μ r := by
  intro k d R f J _ hw hj
  have hp (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0)) :=
    Route.weighted_limit
      (fun n => Finset.measurable_prod Finset.univ (fun i _ =>
        measurable_smoothSum r (s n) (hs n) (d i) R (hw i).continuous.measurable))
      (Route.tendstoInMeasure_prod
        (fun i n => measurable_smoothSum r (s n) (hs n) (d i) R (hw i).continuous.measurable)
        (fun i => hj i s hs hl))
      (smoothSum_products w hK r hw s hs hl)
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  exact ⟨(hp t ht tendsto_one_div_add_atTop_nhds_zero_nat).1,fun s hs hl => (hp s hs hl).2⟩

end StressTensor.Orbit
end
