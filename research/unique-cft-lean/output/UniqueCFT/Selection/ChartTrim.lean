module

public import UniqueCFT.Selection.ChartReadout
import Mathlib.Tactic.Linarith

/-! A bounded energy cannot stay away from zero deep inside a long
power-controlled path. Trimming a fixed number of final steps costs
only a bounded shift of the limiting observation. This replaces any
restart or continuity hypothesis on the endpoint energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter
open scoped Topology

variable {X A Z : Type*} [MetricSpace Z] {Y : ℝ → X} {U : Set X}
    {g : ChartGrid A} {E : A → ℕ → ℝ} {z : A → ℕ → Z} {d : PowerControl}

/-- Uniform energy bounds on late confined prefixes of a chart. -/
def BoundedEnergy (g : ChartGrid A) (Y : ℝ → X) (U : Set X) (E : A → ℕ → ℝ) : Prop :=
  ∃ (B T : ℝ) (m : ℕ), ∀ i k, T ≤ g.time i → m ≤ k → g.Confined Y U i k → |E i k| ≤ B

namespace PowerControl

variable {x y v ε c B : ℝ} {e : ℕ → ℝ} {l j k : ℕ}

theorem Step.mono (h : d.Step x y v) : x ≤ y :=
  sub_nonneg.mp ((mul_nonneg d.gain.le (sq_nonneg v)).trans h.2.1)

theorem Step.away (h : d.Step x y v) (he : 0 < ε) (hx : ε ≤ |x|) :
    d.a * (ε^d.p / (d.b + 1))^2 ≤ y - x := by
  have hb := add_pos_of_nonneg_of_pos d.slope zero_lt_one
  have hv : ε^d.p / (d.b + 1) ≤ v := by
    rw [div_le_iff₀ hb]
    linarith only [(Real.rpow_le_rpow he.le hx d.nonneg).trans h.2.2.1,h.1]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg he.le _) hb.le) hv 2) d.gain.le).trans h.2.1

private theorem segment_mono (h : ∀ i, l ≤ i → i < k → ∃ v, d.Step (e i) (e (i+1)) v)
    {i j : ℕ} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ k) : e i ≤ e j := by
  rw [← sub_nonneg,← Finset.sum_Ico_sub e hij]
  refine Finset.sum_nonneg fun n hn => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
  obtain ⟨v,hv⟩ := h n (hi.trans hl) (hu.trans_le hj)
  exact sub_nonneg.mpr hv.mono

private theorem segment_gain (h : ∀ i, l ≤ i → i < k → ∃ v, d.Step (e i) (e (i+1)) v)
    (he : 0 < ε) {i j : ℕ} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ k)
    (ha : ∀ n, i ≤ n → n < j → ε ≤ |e n|) :
    ((j-i:ℕ):ℝ) * (d.a * (ε^d.p / (d.b + 1))^2) ≤ e j - e i := by
  rw [← Finset.sum_Ico_sub e hij]
  have ht (n) (hn : n ∈ Finset.Ico i j) :
      d.a * (ε^d.p / (d.b + 1))^2 ≤ e (n+1) - e n := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    obtain ⟨v,hv⟩ := h n (hi.trans hl) (hu.trans_le hj)
    exact hv.away he (ha _ hl hu)
  simpa only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] using Finset.sum_le_sum ht

/-- Only a bound for the energy difference of the entire segment is needed. -/
theorem small_interior (d : PowerControl) (B : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (e : ℕ → ℝ) (l j k : ℕ), l+m ≤ j → j+m ≤ k → e k - e l ≤ B →
      (∀ i, l ≤ i → i < k → ∃ v, d.Step (e i) (e (i+1)) v) → |e j| < ε := by
  let c := d.a * (ε^d.p / (d.b + 1))^2
  have hc : 0 < c := mul_pos d.gain (sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos he _)
    (add_pos_of_nonneg_of_pos d.slope one_pos)))
  obtain ⟨m,hm⟩ := exists_nat_gt (B / c)
  have hlarge := (div_lt_iff₀ hc).mp hm
  refine ⟨m,?_⟩
  intro e l j k hl hk hb h
  have hlj : l ≤ j := by omega
  have hjk : j ≤ k := by omega
  have ht {a b : ℕ} (hab : a+m ≤ b) : B < ((b-a:ℕ):ℝ) * c :=
    hlarge.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show m ≤ b-a by omega)) hc.le)
  have hleft := segment_mono h le_rfl hlj hjk
  have hright := segment_mono h hlj hjk le_rfl
  apply abs_lt.mpr
  constructor
  · by_contra! hb'
    have hg := segment_gain h he le_rfl hlj hjk (fun i hi hij =>
      le_trans (by linarith only [hb',segment_mono h hi hij.le hjk] : ε ≤ -e i) (neg_le_abs _))
    exact (ht hl).not_ge (hg.trans ((sub_le_sub_right hright _).trans hb))
  · by_contra! hb'
    have hg := segment_gain h he hlj hjk le_rfl (fun i hi hij =>
      (hb'.trans (segment_mono h hlj hi hij.le)).trans (le_abs_self _))
    exact (ht hk).not_ge (hg.trans ((sub_le_sub_left hleft _).trans hb))

end PowerControl

theorem HasPowerBudget.small_trim [MetricSpace X] (h : HasPowerBudget g Y U d E z)
    (hb : BoundedEnergy g Y U E) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ h : ℕ, m ≤ h → ∀ {x : X} {i : ℕ → A} {k : ℕ → ℕ},
      AtEndpoint g Y U x i k → ∀ᶠ j in atTop, |d.primitive (E (i j) (k j - h))| < ε := by
  obtain ⟨_,T,l,_,hseg⟩ := h
  obtain ⟨B,T',l',hB⟩ := hb
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (d.continuous_primitive.continuousAt
    (x := 0)) ε he
  obtain ⟨m,hm⟩ := d.small_interior (B+B) hδ
  refine ⟨m,?_⟩
  intro a ha x i k hx
  filter_upwards [hx.late.eventually_ge_atTop T,hx.late.eventually_ge_atTop T',
    hx.long.eventually_ge_atTop (l+l'+m+a),hx.stays] with j ht ht' hk hc
  obtain ⟨v,_,hstep,_⟩ := hseg _ (l+l') (k j) ht (by omega) (by omega) hc
  have hl := (abs_le.mp (hB _ (l+l') ht' (by omega) (g.confined_prefix hc (by omega)))).1
  have hu := (abs_le.mp (hB _ (k j) ht' (by omega) hc)).2
  have hh := hm (E (i j)) (l+l') (k j-a) (k j) (by omega) (by omega) (by linarith only [hl,hu])
    (fun n hn hn' => ⟨v n,(hstep n (Finset.mem_Ico.mpr ⟨hn,hn'⟩)).1⟩)
  have hd : dist (E (i j) (k j-a)) 0 < δ := by rwa [Real.dist_eq,sub_zero]
  simpa only [Real.dist_eq,PowerControl.primitive_zero,sub_zero] using hsmall hd

end UniqueCFT.Selection
end
