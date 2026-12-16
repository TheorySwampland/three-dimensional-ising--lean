module

public import UniqueCFT.Analysis.Rigidity.Newton.Tracks
public import UniqueCFT.Analysis.Rigidity.Newton.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common power substitution for all branches. At any parameter
where all differences have settled leading orders, their signs agree
on one neighborhood of the positive half axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Track E} {a : E} {A : Set E}

def ramify (d : ℕ) (f : Track E) (z : E × ℝ) := f (z.1,z.2^d)

theorem analytic_multiple {d : ℕ} (hf : AnalyticAt ℝ (ramify d f) (a,0))
    {k : ℕ} (hk : 0 < k) : AnalyticAt ℝ (ramify (d*k) f) (a,0) := by
  have he : ramify (d*k) f = ramify d f ∘ (fun z : E × ℝ => (z.1,z.2^k)) := by
    funext z
    rw [ramify,Function.comp_apply,ramify,mul_comm d k,pow_mul]
  rw [he]
  apply hf.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.pow k))
  change (a,(0:ℝ)^k) = (a,0)
  rw [zero_pow hk.ne']

theorem common_power (B : Finset (Track E)) (hb : ∀ b ∈ B, Branch b a) :
    ∃ d : ℕ, 0 < d ∧ ∀ b ∈ B, AnalyticAt ℝ (ramify d b) (a,0) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert b B _ ih =>
    obtain ⟨k,hk,hb'⟩ := hb b (Finset.mem_insert_self _ _)
    obtain ⟨d,hd,h⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨d*k,Nat.mul_pos hd hk,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rw [mul_comm]
      exact analytic_multiple (d := k) hb' hd
    exact analytic_multiple (h g hg) hk

theorem settled_order (h : Settled f a) :
    ∀ᶠ p in 𝓝 ((a,(0:ℝ)),(a,(0:ℝ))), 0 < p.2.2 → p.2.2 ≤ p.1.2 →
      0 ≤ f p.1 → 0 ≤ f p.2 ∧ f p.2 ≤ 3*f p.1 := by
  have hl : Tendsto Prod.fst (𝓝 ((a,(0:ℝ)),(a,(0:ℝ)))) (𝓝 (a,0)) := continuous_fst.tendsto _
  have hr : Tendsto Prod.snd (𝓝 ((a,(0:ℝ)),(a,(0:ℝ)))) (𝓝 (a,0)) := continuous_snd.tendsto _
  rcases h with h|⟨n,u,hu,hn,he⟩
  · filter_upwards [hl.eventually h,hr.eventually h] with p hp hq
    simp only [hp,hq,mul_zero,le_refl,and_self,implies_true]
  rcases lt_or_gt_of_ne hn with hn|hn
  · have hs := hu.continuousAt.eventually (gt_mem_nhds hn)
    filter_upwards [hl.eventually he,hl.eventually hs] with p hp hs ht hm hf
    rw [hp] at hf
    exact False.elim ((mul_neg_of_pos_of_neg (pow_pos (ht.trans_le hm) n) hs).not_ge hf)
  have hs : ∀ᶠ x in 𝓝 (a,(0:ℝ)), u (a,0)/2 < u x ∧ u x < 3*u (a,0)/2 :=
    hu.continuousAt.eventually (Ioo_mem_nhds (by linarith only [hn]) (by linarith only [hn]))
  filter_upwards [hl.eventually he,hr.eventually he,hl.eventually hs,hr.eventually hs]
    with p hp hq hs ht h₁ h₂ _
  rw [hp,hq]
  have hu' : 0 ≤ u p.2 := ((half_pos hn).trans ht.1).le
  refine ⟨mul_nonneg (pow_pos h₁ n).le hu',?_⟩
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ h₁.le h₂ n) (by linarith only [hs.1,ht.2]) hu'
    (pow_pos (h₁.trans_le h₂) n).le

def Ordered (B : Finset (Track E)) (d : ℕ) (a : E) :=
  ∀ᶠ p in 𝓝 ((a,(0:ℝ)),(a,(0:ℝ))), 0 < p.2.2 → p.2.2 ≤ p.1.2 →
    ∀ b ∈ B, ∀ c ∈ B, ramify d b p.1 ≤ ramify d c p.1 →
      ramify d b p.2 ≤ ramify d c p.2 ∧
      ramify d c p.2-ramify d b p.2 ≤ 3*(ramify d c p.1-ramify d b p.1)

theorem ordered_near (B : Finset (Track E)) {d : ℕ}
    (hb : ∀ b ∈ B, AnalyticAt ℝ (ramify d b) (a,0))
    (ha : a ∈ A) (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Ordered B d y := by
  let D (i : Track E × Track E) := fun z => ramify d i.2 z - ramify d i.1 z
  have hh : ∀ i ∈ B ×ˢ B, AnalyticAt ℝ (D i) (a,0) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hi
    exact (hb _ h₂).sub (hb _ h₁)
  apply (Detects.finite _ ha hd hh).mono
  rintro y ⟨hy,h⟩
  refine ⟨hy,?_⟩
  have hu := (eventually_all_finset _).mpr
    (fun i hi => settled_order (h i hi))
  filter_upwards [hu] with p hp hs ht b hb c hc hbc
  obtain ⟨hl,hr⟩ := hp (b,c) (Finset.mem_product.mpr ⟨hb,hc⟩) hs ht (sub_nonneg.mpr hbc)
  exact ⟨sub_nonneg.mp hl,hr⟩

end UniqueCFT.Rigidity.Newton
end
