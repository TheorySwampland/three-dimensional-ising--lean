module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRatio
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitShare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A single packet selected after seeing the nonnegative vertex
prices suffices. Neither its support nor its weights need to cover
the other vertices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric Finset
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def gain (p : ℕ → E) (J : Fin (n+1) → E) (u : Fin (n+1) → ℝ) : ℝ :=
  -(∑ i, ⟪u i • J i,p i⟫)

def CompactGain (p : ℕ → E) (J : Fin (n+1) → E) (u : Fin (n+1) → ℝ)
    (s : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ size u ≤ N ∧ net J u = 0 ∧ 0 < gain p J u ∧
    cost (fun i => ‖p (i+1)-p i‖) n Fin.val J u ≤ B*gain p J u ∧
    (∑ i, u i*s i) ≤ B*gain p J u

def Extract (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (1:ℝ), ∃ K ≥ (0:ℝ), ∀ (p J : ℕ → E) (l s : ℕ → ℝ)
    (n : ℕ), (∀ k ≤ n, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) →
    l n = 0 → (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ s i) →
    (∑ i ∈ range (n+1), s i) < (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) →
    ∃ u : Fin (n+1) → ℝ, CompactGain p (fun i => J i) u s N B ∧
      Affordable p (fun i => J i) u K

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem Extract.control (h : Extract E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) : EdgeControl F := by
  obtain ⟨N,B,hB,K,hK,h⟩ := h
  have hb := zero_lt_one.trans_le hB
  let ε := 1/(4*(K+1)*B)
  have hε : 0 < ε := by unfold ε; positivity
  have he : (K+1)*ε*B = 1/4 := by unfold ε; field_simp
  obtain ⟨C,hC,r,hr,hs⟩ := packet_price hF hz hn N hK hε
  have hc := zero_lt_one.trans_le hC
  have hA : 1 ≤ 4*B*C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hC
  refine ⟨4*B*C,hA,r,hr,?_⟩
  intro p l b a n hp hℓ hl hb' ha
  let J := Velocity.current F p l b a
  let t := fun i => ‖p i‖*‖force F p l b a i‖
  let s := fun i => 4*B*C*t i
  have hS (i) : 0 ≤ s i := mul_nonneg (zero_le_one.trans hA)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_contra! hu
  have hs' : (∑ i ∈ range (n+1), s i) < ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 := by
    simpa only [s,← mul_sum,t,defect] using hu
  obtain ⟨w,⟨hw,hm,hnet,hg,hcost,hw'⟩,hf⟩ :=
    h p J l s n (fun k _ => current_sum _ _ _ _ _ _) hl hℓ hS hs'
  have hv := hs p l b a n hp hb' ha w hw hm hnet hf
  have hpos : 0 ≤ (∑ i, w i * (a i * ‖p i‖^2))/C :=
    div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hw i) (mul_nonneg (ha _) (sq_nonneg _))) hc.le
  have hd := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ (K+1)*ε)
  rw [← mul_assoc,he] at hd
  have hq : 4*C*(∑ i, w i*t i) ≤ gain p (fun i => J i) w := by
    apply (mul_le_mul_iff_right₀ hb).mp
    refine le_trans (le_of_eq ?_) hw'
    rw [← mul_assoc,mul_sum]
    exact sum_congr rfl fun i _ => by unfold s; ring
  simp only [gain,J,t] at hg hd hq
  linarith only [hg,hd,hq,hpos.trans hv]

theorem Extract.speed (h : Extract E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C :=
  (h.control hF hz hn).speed hF hz hn

end UniqueCFT.Rigidity.Velocity.Circuit
end
