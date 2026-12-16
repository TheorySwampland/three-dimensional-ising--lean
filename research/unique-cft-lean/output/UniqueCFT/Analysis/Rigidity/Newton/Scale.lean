module

public import UniqueCFT.Analysis.Rigidity.NewtonData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One step of the Newton construction. Use the smallest ratio of
the parameter order to the drop in the angular degree. The resulting
integral powers have nonnegative exponents after extracting the common
factor, and some lower term survives at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Data

open Filter Set Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {m : ℕ} (d : Data f a m)

structure Scale where
  p : ℕ
  q : ℕ
  p_pos : 0 < p
  q_pos : 0 < q
  le : ∀ j ∈ d.indices, q*(m+1) ≤ q*j + p*d.order j
  touch : ∃ j ∈ d.indices, q*(m+1) = q*j + p*d.order j

theorem scale_exists (h : d.indices.Nonempty) : Nonempty (Scale d) := by
  obtain ⟨i,hi,he⟩ := d.indices.exists_min_image
    (fun j => (d.order j : ℝ)/(m+1-j:ℕ)) h
  have hb (j : ℕ) (hj : j ∈ d.indices) : j < m+1 := Nat.lt_succ_of_lt (d.below j hj)
  have hp : 0 < m+1-i := Nat.sub_pos_of_lt (hb _ hi)
  have hl (j : ℕ) (hj : j ∈ d.indices) :
      d.order i * (m+1-j) ≤ (m+1-i)*d.order j := by
    have hj' := Nat.sub_pos_of_lt (hb _ hj)
    have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp (he j hj)
    rw [mul_comm (d.order j : ℝ)] at hh
    exact_mod_cast hh
  have hm (j : ℕ) (hj : j ∈ d.indices) :
      d.order i * (m+1) = d.order i*j + d.order i*(m+1-j) := by
    rw [← Nat.mul_add,Nat.add_sub_of_le (hb j hj).le]
  refine ⟨⟨m+1-i,d.order i,hp,d.positive i hi,?_,i,hi,?_⟩⟩
  · exact fun j hj => (hm j hj).trans_le (Nat.add_le_add_left (hl j hj) _)
  · rw [hm i hi,Nat.mul_comm (d.order i) (m+1-i)]

namespace Scale

variable {d} (s : Scale d)

def excess (j : ℕ) := s.q*j+s.p*d.order j-s.q*(m+1)

def rescale (z : (E × ℝ) × ℝ) : (E × ℝ) × ℝ :=
  ((z.1.1,z.1.2^s.p),z.1.2^s.q*z.2)

def reduced (z : (E × ℝ) × ℝ) :=
  (∑ j ∈ d.indices, z.2^j * (z.1.2 ^ s.excess j * d.c j (z.1.1,z.1.2^s.p))) +
    z.2^(m+1)*tail f (m+1) (s.rescale z)

theorem rescale_zero (a : E) (u : ℝ) :
    s.rescale ((a,0),u) = ((a,0),0) := by
  simp only [rescale,zero_pow s.p_pos.ne',zero_pow s.q_pos.ne',zero_mul]

theorem rescale_analytic (z : (E × ℝ) × ℝ) : AnalyticAt ℝ s.rescale z := by
  have h₁ : AnalyticAt ℝ (fun v : (E × ℝ) × ℝ => v.1.1) z :=
    analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun v : (E × ℝ) × ℝ => v.1.2) z :=
    analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
  exact (h₁.prod (h₂.pow s.p)).prod ((h₂.pow s.q).mul analyticAt_snd)

theorem analytic (u : ℝ) : AnalyticAt ℝ s.reduced ((a,0),u) := by
  let z := ((a,(0:ℝ)),u)
  have h₁ : AnalyticAt ℝ (fun v : (E × ℝ) × ℝ => v.1.1) z :=
    analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun v : (E × ℝ) × ℝ => v.1.2) z :=
    analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
  have h₃ : AnalyticAt ℝ (fun v : (E × ℝ) × ℝ => v.2) z := analyticAt_snd
  have ht := (analytic_tail d.centered.analytic (m+1)).comp_of_eq
    (s.rescale_analytic z) (s.rescale_zero a u)
  unfold reduced
  refine AnalyticAt.add ?_ ((h₃.pow _).mul ht)
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact (h₃.pow _).mul ((h₂.pow _).mul ((d.analytic j hj).comp_of_eq
    (h₁.prod (h₂.pow s.p)) (by simp only [z,zero_pow s.p_pos.ne'])))

theorem identity (z : (E × ℝ) × ℝ)
    (h : f (s.rescale z) =
      (∑ j ∈ d.indices, (s.rescale z).2^j*((s.rescale z).1.2^d.order j*d.c j (s.rescale z).1)) +
      (s.rescale z).2^(m+1)*tail f (m+1) (s.rescale z)) :
    f (s.rescale z) = z.1.2^(s.q*(m+1))*s.reduced z := by
  rw [h,reduced,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have he : s.q*(m+1) + s.excess j = s.q*j+s.p*d.order j :=
      Nat.add_sub_of_le (s.le j hj)
    simp only [rescale,mul_pow,← pow_mul]
    calc
      _ = z.1.2^(s.q*j+s.p*d.order j)*z.2^j*d.c j (z.1.1,z.1.2^s.p) := by
        rw [pow_add]
        ring
      _ = _ := by rw [← he,pow_add]; ring
  · simp only [rescale,mul_pow,pow_mul,mul_assoc]

theorem identity_near (u : ℝ) : ∀ᶠ z in 𝓝 ((a,(0:ℝ)),u),
    f (s.rescale z) = z.1.2^(s.q*(m+1))*s.reduced z := by
  have h : Tendsto s.rescale (𝓝 ((a,0),u)) (𝓝 ((a,0),0)) := by
    simpa only [s.rescale_zero] using (s.rescale_analytic ((a,0),u)).continuousAt.tendsto
  exact (h.eventually d.expansion).mono fun z hz => s.identity z hz

end Scale
end UniqueCFT.Rigidity.Newton.Data
end
