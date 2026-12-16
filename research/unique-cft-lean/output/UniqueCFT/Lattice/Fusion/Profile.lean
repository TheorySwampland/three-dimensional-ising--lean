module

public import UniqueCFT.Lattice.Fusion.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the three normalized legs of an ordered double visit.
The two middle sites may coincide on a single shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {ι : Type*} {N : ℕ}

def response (S : Fin N → Finset ι) (A B : ι → ℝ) (i : Fin N) :=
  avg (S i) fun z => A z * B z

/-- The same conditions apply to the free endpoints and to the two ghost spins. -/
structure Profile (S : Fin N → Finset ι) (A B : ι → ℝ) (P : ι → ι → ℝ) (K δ : ℝ) :
    Prop where
  nonempty : ∀ i, (S i).Nonempty
  left : ∀ i z, z ∈ S i → 0 ≤ A z ∧ A z ≤ K
  right : ∀ i z, z ∈ S i → 0 ≤ B z ∧ B z ≤ K
  middle : ∀ i j z w, z ∈ S i → w ∈ S j → 0 ≤ P z w
  same : ∀ i, avg₂ (S i) (S i) P ≤ K
  forward : ∀ i j, i < j → ∀ z ∈ S i, ∀ w ∈ S j, P z w ≤ 1 + δ
  reverse : ∀ i j, i < j → ∀ z ∈ S i, ∀ w ∈ S j, P w z ≤ δ
  oscillation : ∀ i j, i < j → ∀ z ∈ S i, ∀ w ∈ S j, B w ≤ B z + δ

variable {A B : ι → ℝ} {P : ι → ι → ℝ} {K δ : ℝ} {S : Fin N → Finset ι}

private theorem twice_scalar {a b c d p q : ℝ} (ha : 0 ≤ a ∧ a ≤ K)
    (hb : 0 ≤ b ∧ b ≤ K) (hc : 0 ≤ c ∧ c ≤ K) (hd : 0 ≤ d ∧ d ≤ K)
    (hq : 0 ≤ q) (hu : p ≤ 1 + δ)
    (hv : q ≤ δ) (ho : d ≤ b + δ) :
    a * p * d + c * q * b ≤ a * b + (2*K^2 + K)*δ := by
  have hδ := hq.trans hv
  have hK := ha.1.trans ha.2
  have hw : p * d ≤ b + (1 + K) * δ := by
    linarith only [ho, mul_le_mul_of_nonneg_right hu hd.1,
      mul_le_mul_of_nonneg_left hd.2 hδ]
  have h₁ := mul_le_mul_of_nonneg_left hw ha.1
  have h₂ := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ (1 + K) * δ by positivity)
  have h₃ := mul_le_mul (mul_le_mul hc.2 hv hq hK) hb.2 hb.1 (mul_nonneg hK hδ)
  linarith only [h₁, h₂, h₃]

theorem Profile.pair (h : Profile S A B P K δ) (i j : Fin N) (hij : i < j) :
    avg₂ (S i) (S j) (twice A B P) ≤ response S A B i + (2*K^2 + K)*δ := by
  have he : response S A B i + (2*K^2 + K)*δ =
      avg (S i) (fun z => A z * B z + (2*K^2 + K)*δ) := by
    conv_lhs => rhs; rw [← avg_const (h.nonempty i) ((2*K^2 + K)*δ)]
    simp only [response, avg, Finset.sum_add_distrib, mul_add]
  rw [he]
  exact avg_mono fun z hz => avg_le (h.nonempty j) fun w hw =>
    twice_scalar (h.left i z hz) (h.right i z hz) (h.left j w hw) (h.right j w hw)
      (h.middle j i w z hw hz)
      (h.forward i j hij z hz w hw) (h.reverse i j hij z hz w hw)
      (h.oscillation i j hij z hz w hw)

theorem Profile.diagonal (h : Profile S A B P K δ) (i : Fin N) :
    avg₂ (S i) (S i) (twice A B P) ≤ 2*K^3 := by
  have he (z) (hz : z ∈ S i) (w) (hw : w ∈ S i) :
      A z * P z w * B w ≤ K^2 * P z w := by
    have ha := h.left i z hz
    have hb := h.right i w hw
    rw [mul_right_comm, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2))
      (h.middle i i z w hz hw)
  have hm : avg₂ (S i) (S i) (twice A B P) ≤
      avg₂ (S i) (S i) (fun z w => K^2 * P z w + K^2 * P w z) :=
    avg_mono fun z hz => avg_mono fun w hw => add_le_add (he z hz w hw) (he w hw z hz)
  have ha : avg₂ (S i) (S i) (fun z w => K^2 * P z w + K^2 * P w z) =
      2 * K^2 * avg₂ (S i) (S i) P := by
    simp only [avg₂, avg, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun z w => P w z)]
    ring
  exact hm.trans (ha.trans_le ((mul_le_mul_of_nonneg_left (h.same i)
    (show 0 ≤ 2 * K ^ 2 by positivity)).trans_eq (by ring)))

section Current

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {D : Finset V} {a b : V} {p q : ℝ}
    {z : ι → V} {w : ι → ℝ}

/-- The normalized legs at the two ends and the normalized middle kernel. -/
abbrev Factors (g : Graph V E) (D : Finset V) (a b : V) (p q : ℝ)
    (S : Fin N → Finset ι) (z : ι → V) (w : ι → ℝ) (K δ : ℝ) : Prop :=
  Profile S (fun i => p * g.corrIn D a (z i) / w i)
    (fun j => g.corrIn D (z j) b / q)
    (fun i j => g.corrIn D (z i) (z j) / w j) K δ

theorem visit_of_factors (f : Factors g D a b p q S z w K δ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : ∀ i x, x ∈ S i → 0 < w x) :
    VisitBound (sector g D a b p q) (fun i => sample (S i) z w) (2*K^3) ((2*K^2+K)*δ) := by
  refine ⟨sector_mono g D a b p q hp hq, ?_, ?_⟩
  · intro i
    rw [sq]
    exact (sector_pair g D a b p q hp hq _ _ z w (hw i) (hw i)).trans (f.diagonal i)
  · intro i j hij
    rw [sector_sample]
    exact (sector_pair g D a b p q hp hq _ _ z w (hw i) (hw j)).trans (f.pair i j hij)

theorem concentrated_of_factors (f : Factors g D a b p q S z w K δ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : ∀ i x, x ∈ S i → 0 < w x)
    (hm : (p / q) * g.corrIn D a b ≤ 2*K^3)
    (hf : ∀ i x, x ∈ S i →
      (p / q) * g.corrIn D a b - (2*K^2+K)*δ ≤
        (p * g.corrIn D a (z x) / w x) * (g.corrIn D (z x) b / q)) :
    Concentrated (sector g D a b p q) (fun i => sample (S i) z w)
      (2*K^3) ((2*K^2+K)*δ) := by
  refine ⟨visit_of_factors f hp hq hw, ?_, ?_⟩
  · rwa [sector_apply, leg_one]
  · intro i
    rw [sector_sample, sector_apply, leg_one]
    exact le_avg (f.nonempty i) (hf i)

end Current

end UniqueCFT.Fusion

end
