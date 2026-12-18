module

public import StressTensor.Route.Diamond
import NonzeroQFT.BalancedLowerActual

/-! A fixed positive startup for the four-face average using site mirrors,
with no need to compare a moving half-lattice shell to a centered one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (criticalBeta_pos)
open scoped Topology

variable {β : ℝ} {R : ℕ} {N M : ℤ} {h k : ℕ} {W : BoxConfig R → ℝ}

def face (R : ℕ) (N : ℤ) (h : ℕ) (σ : BoxConfig R) : ℝ := -Jface h (axis N) (extend R σ)

def faceAvg (β : ℝ) (N : ℤ) (W : BoxConfig R → ℝ) (h : ℕ) : ℝ :=
  avg β (fun σ => face R N h σ * W σ)

theorem face_pos (hN : N.natAbs ≤ R) (hh : h ≤ R) (hp : 0 < h) :
    faceAvg β N W h = 8 * avg β (fun σ => corner N h h σ * W σ) := by
  unfold faceAvg
  rw [← avg_mul]
  apply avg_congr
  intro σ
  rw [face, neg_Jface_pos hN hh hp, mul_assoc]
  rfl

def OffPlane (N : ℤ) (W : BoxConfig R → ℝ) : Prop :=
  ∀ i j : ℕ, Positive coordinate R (grid N i j) 0 W

theorem face_away (hne : M ≠ N) (hM : M.natAbs ≤ R) (hk : k ≤ R) (hr : 1 ≤ R) :
    OffPlane N (face R M k) := by
  intro i j
  by_cases hp : k = 0
  · subst k
    rw [show face R M 0 = (fun σ => armA M σ + armBC M σ) from
      funext (neg_Jface_zero hM hr)]
    have h₀ := Positive.external (grid_valid hM (Nat.zero_le R) (Nat.zero_le R))
      (grid_ne_of_ne hne 0 0 i j) 0
    have h₁ := Positive.external (grid_valid hM hr (Nat.zero_le R))
      (grid_ne_of_ne hne 1 0 i j) 1
    have h₂ := Positive.external (grid_valid hM (Nat.zero_le R) hr)
      (grid_ne_of_ne hne 0 1 i j) 2
    have h₃ := Positive.external (grid_valid hM hr hr) (grid_ne_of_ne hne 1 1 i j) 3
    exact (h₀.mul h₃).add (h₁.mul h₂)
  rw [show face R M k = (fun σ => 8 * corner M k k σ) from
    funext (neg_Jface_pos hM hk (Nat.pos_of_ne_zero hp))]
  exact (Positive.AD (grid_valid hM hk hk) (grid_ne_of_ne hne k k i j)).smul
    (by norm_num : (0 : ℝ) ≤ 8)

def facePair (ν : CriticalState) (N M : ℤ) (h k : ℕ) : ℝ :=
  ∫ σ, Jface h (axis N) σ * Jface k (axis M) σ ∂ν.val.toMeasure

theorem facePair_comm (ν : CriticalState) (N M : ℤ) (h k : ℕ) :
    facePair ν N M h k = facePair ν M N k h := by
  unfold facePair
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem tendsto_faceAvg (ν : CriticalState) (N M : ℤ) (h k : ℕ) :
    Tendsto (fun R : ℕ => faceAvg criticalBeta N (face R M k) h) atTop
      (𝓝 (facePair ν N M h k)) := by
  simpa only [faceAvg, face, avg, neg_mul_neg, facePair] using
    tendsto_Jface_pair ν h k (axis N) (axis M)

namespace Rule

variable (r : Rule β)

def faceRate : ℝ := r.rate ^ 2 / 16

theorem faceRate_pos : 0 < r.faceRate :=
  div_pos (pow_pos r.rate_pos 2) (by norm_num)

theorem faceRate_le : r.faceRate ≤ r.rate ^ 2 :=
  div_le_self (sq_nonneg _) (by norm_num)

theorem faceRate_lt : r.faceRate < 1 :=
  r.faceRate_le.trans_lt (pow_lt_one₀ r.rate_pos.le r.rate_lt_one (by decide))

theorem face_first (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : OffPlane N W) :
    r.faceRate * faceAvg β N W 1 ≤ faceAvg β N W 0 := by
  rw [face_pos hN hr one_pos, faceRate]
  have hp : 0 ≤ avg β (fun σ => corner N 1 1 σ * W σ) :=
    r.poly.nonneg (coordinateEdges R) ((Good.AD (grid_valid hN hr hr)).mul (hw 1 1).good)
  have h := r.diamond hN hr (hw 1 1).good
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.rate_pos.le r.rate_le_d 2) hp
  unfold faceAvg face
  linarith only [h, hl]

theorem face_step (hN : N.natAbs ≤ R) (hh : h+1 ≤ R) (hp : 0 < h) (hw : OffPlane N W) :
    Comparison r.faceRate (faceAvg β N W (h+1)) (faceAvg β N W h) := by
  have h₀ := Nat.le_of_succ_le hh
  have h₁ := Nat.succ_pos h
  have hl := r.compare_edge (coordinateEdges R)
    (grid_valid hN hh hh) (grid_valid hN hh h₀)
    (grid_open N h₁ h₁) (grid_open N h₁ hp)
    (by intro he; have hf := (grid_inj N).mp he; omega)
    ⟨1, Or.inr (grid_succ_right N (h+1) h)⟩ (hw _ _) (hw _ _)
  have hr := r.compare_edge (coordinateEdges R)
    (grid_valid hN hh h₀) (grid_valid hN h₀ h₀)
    (grid_open N h₁ hp) (grid_open N hp hp)
    (by intro he; have hf := (grid_inj N).mp he; omega)
    ⟨0, Or.inr (grid_succ_left N h h)⟩ (hw _ _) (hw _ _)
  rw [face_pos hN hh h₁, face_pos hN h₀ hp]
  exact ((hl.trans hr).scale (by norm_num : (0 : ℝ) ≤ 8)).weaken
    r.faceRate_pos.le (by rw [← sq]; exact r.faceRate_le)

theorem face_chain (hN : N.natAbs ≤ R) (hh : h ≤ R) (hp : 0 < h) (hw : OffPlane N W) :
    r.faceRate ^ h * faceAvg β N W h ≤ faceAvg β N W 0 := by
  induction h, hp using Nat.le_induction with
  | base => rw [pow_one]; exact r.face_first hN hh hw
  | succ h hp ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (r.face_step hN hh hp hw).lower
      (pow_nonneg r.faceRate_pos.le _)).trans (ih (Nat.le_of_succ_le hh))

variable (s : Rule criticalBeta) (ν : CriticalState)

theorem face_single (hne : N ≠ M) (hpos : 0 < h) (k : ℕ) :
    0 ≤ facePair ν N M h k ∧
    s.faceRate ^ h * facePair ν N M h k ≤ facePair ν N M 0 k := by
  have h1 := tendsto_faceAvg ν N M h k
  have h₀ := tendsto_faceAvg ν N M 0 k
  constructor
  · apply ge_of_tendsto h1
    filter_upwards [eventually_ge_atTop N.natAbs, eventually_ge_atTop M.natAbs,
      eventually_ge_atTop h, eventually_ge_atTop k] with R hN hM hh hk
    rw [face_pos hN hh hpos]
    exact mul_nonneg (by norm_num) (s.poly.nonneg (coordinateEdges R)
      ((Good.AD (grid_valid hN hh hh)).mul
        (face_away hne.symm hM hk (hpos.trans_le hh) h h).good))
  apply le_of_tendsto_of_tendsto (h1.const_mul _) h₀
  filter_upwards [eventually_ge_atTop N.natAbs, eventually_ge_atTop M.natAbs,
    eventually_ge_atTop h, eventually_ge_atTop k] with R hN hM hh hk
  exact s.face_chain hN hh hpos (face_away hne.symm hM hk (hpos.trans_le hh))

theorem face_double (hne : N ≠ M) (hpos : 0 < h) :
    s.faceRate ^ (2 * h) * facePair ν N M h h ≤ facePair ν N M 0 0 := by
  have h1 := (s.face_single ν hne hpos h).2
  have h2 := (s.face_single ν hne.symm hpos 0).2
  rw [facePair_comm ν M N h 0, facePair_comm ν M N 0 0] at h2
  rw [two_mul, pow_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg s.faceRate_pos.le _)).trans h2

end Rule

theorem face_comparison :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (ν : CriticalState) (N M : ℤ), N ≠ M →
      ∀ (h : ℕ), 0 < h →
        (∀ k, 0 ≤ facePair ν N M h k ∧ c ^ h * facePair ν N M h k ≤ facePair ν N M 0 k) ∧
        c ^ (2 * h) * facePair ν N M h h ≤ facePair ν N M 0 0 := by
  obtain ⟨r⟩ := Rule.exists_rule (β := criticalBeta) criticalBeta_pos
  exact ⟨r.faceRate, r.faceRate_pos, r.faceRate_lt,
    fun ν _ _ hne _ hp => ⟨r.face_single ν hne hp, r.face_double ν hne hp⟩⟩

theorem face_nonneg (ν : CriticalState) {N M : ℤ} (hne : N ≠ M) (h k : ℕ) :
    0 ≤ facePair ν N M h k := by
  obtain ⟨c,hc,_,ht⟩ := face_comparison
  rcases Nat.eq_zero_or_pos h with rfl | hp
  · obtain ⟨h₁,h₂⟩ := (ht ν N M hne 1 one_pos).1 k
    exact (mul_nonneg (pow_nonneg hc.le _) h₁).trans h₂
  exact ((ht ν N M hne h hp).1 k).1

theorem compare_face (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (h N : ℕ), 0 < h → 0 < N →
      0 ≤ c ^ (2 * h) * (∫ σ, Jface h 0 σ * Jface h (Pi.single 2 (N : ℤ)) σ ∂ν.val.toMeasure) ∧
      c ^ (2 * h) * (∫ σ, Jface h 0 σ * Jface h (Pi.single 2 (N : ℤ)) σ ∂ν.val.toMeasure) ≤
        ∫ σ, faceAverage σ 0 0 1 * faceAverage σ (Pi.single 2 (N : ℤ)) 0 1 ∂ν.val.toMeasure := by
  obtain ⟨c,hc,hc',ht⟩ := face_comparison
  refine ⟨c,hc,hc',fun h N hp hn => ?_⟩
  have hne : (0 : ℤ) ≠ (N : ℤ) := by omega
  have H := ht ν 0 N hne h hp
  have ha : axis 0 = 0 := by simp [axis]
  simp only [facePair, ha] at H
  exact ⟨mul_nonneg (pow_nonneg hc.le _) (H.1 h).1, H.2⟩

end StressTensor.Route
end
