module

public import StressTensor.Orbit.Products

/-! Lattice powers and convergence on the exact common realization. The
same limiting variable works for every measurable grid within one mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation StressTensor.Route StressTensor.Cone
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ} {d : Fin 4}
    {J : TemperedField → ℝ} {seed : Seed}

def realized (w : Transfer.Realization ν p mesh μ) (P : ∀ n, Grid (mesh n))
    (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (n : ℕ) : Coupling.Space → ℝ :=
  orbitAverage ν p (P n) R ![d] (fun x => f (x 0)) ∘ w.spin n

theorem realized_eq (w : Transfer.Realization ν p mesh μ) (P : ∀ n, Grid (mesh n))
    (hw : Window d R f) (n : ℕ) :
    realized w P d R f n = fun ω =>
      ∑ g, placed ν p (P n) g (op g d) R f 0 (w.spin n ω) := by
  obtain ⟨_,_,hb⟩ := hw.bound
  exact funext fun ω => (sum_placed _ _ _ _ _ hw.continuous.measurable hb _).symm

theorem measurable_realized (w : Transfer.Realization ν p mesh μ) (P : ∀ n, Grid (mesh n))
    (hw : Window d R f) (n : ℕ) : Measurable (realized w P d R f n) := by
  rw [realized_eq w P hw n]
  exact Finset.measurable_sum _ fun g _ =>
    (measurable_placed ν p (P n) g (op g d) R hw.continuous.measurable 0).comp
      (w.measure n).measurable

theorem realized_moments
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hw : Window d R f) (k : ℕ) :
    BoundedMean (Coupling.law μ) (fun n ω => |realized w P d R f n ω| ^ (k*2)) := by
  obtain ⟨B,_,hb⟩ := hw.bound
  obtain ⟨δ,hδ,hg⟩ := hw.gap
  let X (g : Fin 4) n := placed ν p (P n) g (op g d) R f 0
  have hm g n : Measurable (X g n) :=
    measurable_placed ν p (P n) g (op g d) R hw.continuous.measurable 0
  simp_rw [realized_eq w P hw]
  refine BoundedMean.sum_power (F := fun g n => X g n ∘ w.spin n)
    (fun g n => (hm g n).comp (w.measure n).measurable) ?_
  intro g
  have hne : g ≠ op g d := by
    intro he
    apply hw.nonzero
    have he' := congrArg (op g) he
    simpa only [op_self,← op_assoc,zero_op] using he'.symm
  have hpair : PairGap g (op g d) f δ := fun x y hx hy => hg _ _ hx hy _ _ hne
  obtain ⟨M,hM⟩ := placed_power_bound w.limit hK P hw.positive hw.continuous.measurable hb
    hδ hpair (k*2)
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  have hi := bounded_power (ρ := ν.val.toMeasure) (hm g n)
    (abs_placed_le ν p (P n) g (op g d) R f hb 0) (k*2)
  have he := (pull_integral (w.measure n) ((hm g n).pow_const (k*2))).trans_le
    (hn 0 (by rw [norm_zero]; positivity))
  have ha (x : ℝ) : |x| ^ (k*2) = x ^ (k*2) := by
    rw [pow_mul,← abs_pow,sq_abs,pow_mul]
  simp only [ha]
  exact ⟨(w.measure n).integrable_comp_of_integrable hi,he⟩

theorem realized_limit
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hw : Window d R f) (hj : Mollifies μ seed d R f J) :
    TendstoInMeasure (Coupling.law μ) (realized w P d R f) atTop (J ∘ Prod.fst) := by
  obtain ⟨B,_,hb⟩ := hw.bound
  obtain ⟨δ,hδ,hg⟩ := hw.single_gap
  obtain ⟨_,_,hl,hm⟩ := joint_limit hc w hK P seed hw.positive hw.continuous.measurable hb hδ hg
  let t (n : ℕ) := 1 / ((n : ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have he := tendstoInMeasure_ae_unique (hm t ht tendsto_one_div_add_atTop_nhds_zero_nat)
    (hj t ht tendsto_one_div_add_atTop_nhds_zero_nat)
  exact hl.congr_right ((Coupling.limit_law μ).quasiMeasurePreserving.ae_eq_comp he)

end StressTensor.Orbit
end
