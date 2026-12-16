module

public import UniqueCFT.Analysis.Rigidity.CenterParameter
public import UniqueCFT.Analysis.Rigidity.Simultaneous
import Mathlib.Tactic.Choose

/-! Preparation of a root of fixed multiplicity on the parameter
slice. After centering, the term one degree below the leading term
vanishes throughout a neighborhood. The remaining coefficients are
either zero or positive integral powers of the small parameter times
analytic units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Hadamard
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {m : ℕ} {A : Set E}

structure Root (f : (E × ℝ) × ℝ → ℝ) (a : E) (m : ℕ) : Prop where
  analytic : AnalyticAt ℝ f ((a,0),0)
  leading : coeff f (m+1) (a,0) ≠ 0
  lower : ∀ j < m+1, ∀ᶠ y in 𝓝 a, coeff f j (y,0) = 0

structure Centered (f : (E × ℝ) × ℝ → ℝ) (a : E) (m : ℕ) : Prop extends Root f a m where
  missing : ∀ᶠ z in 𝓝 (a,(0:ℝ)), coeff f m z = 0

theorem Root.prepare [FiniteDimensional ℝ E] (h : Root f a m) :
    ∃ b : E × ℝ → ℝ, AnalyticAt ℝ b (a,0) ∧ (∀ᶠ y in 𝓝 a, b (y,0) = 0) ∧
      Centered (shifted b f) a m := by
  have hz := h.lower m (Nat.lt_succ_self _)
  obtain ⟨b,hb,h₀,hm,he⟩ := center m h.analytic hz.self_of_nhds h.leading
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hu : ∀ᶠ y in 𝓝 a, b (y,0) = 0 :=
    (hz.and (ht.eventually he)).mono fun _ h => h.2 h.1
  have hf : AnalyticAt ℝ f ((a,0),b (a,0)+0) := by rw [h₀,add_zero]; exact h.analytic
  refine ⟨b,hb,hu,⟨analytic_shifted hf hb,?_,?_⟩,hm⟩
  · rw [coeff_shifted h.analytic hb h₀]
    exact h.leading
  intro j hj
  have ht' : Tendsto (fun y : E => ((y,(0:ℝ)),(0:ℝ))) (𝓝 a) (𝓝 ((a,0),0)) :=
    ht.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.lower j hj,hu,ht.eventually hb.eventually_analyticAt,
    ht'.eventually h.analytic.eventually_analyticAt] with y hy hz hb' hf'
  rwa [coeff_shifted hf' hb' hz]

theorem Centered.near (h : Centered f a m) : ∀ᶠ y in 𝓝 a, Centered f y m := by
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht' : Tendsto (fun y : E => ((y,(0:ℝ)),(0:ℝ))) (𝓝 a) (𝓝 ((a,0),0)) :=
    ht.prodMk_nhds tendsto_const_nhds
  have hh : ∀ᶠ y in 𝓝 a, ∀ j ∈ Finset.range (m+1), ∀ᶠ z in 𝓝 y, coeff f j (z,0) = 0 :=
    (eventually_all_finset _).mpr fun j hj => eventually_eventually_nhds.mpr
      (h.lower j (Finset.mem_range.mp hj))
  filter_upwards [ht'.eventually h.analytic.eventually_analyticAt,
    ht.eventually ((analytic_coeff h.analytic (m+1)).continuousAt.eventually_ne h.leading),
    hh,ht.eventually (eventually_eventually_nhds.mpr h.missing)] with y hy hn hl hm
  exact ⟨⟨hy,hn,fun j hj => hl j (Finset.mem_range.mpr hj)⟩,hm⟩

structure Data (f : (E × ℝ) × ℝ → ℝ) (a : E) (m : ℕ) where
  centered : Centered f a m
  indices : Finset ℕ
  below : ∀ j ∈ indices, j < m
  order : ℕ → ℕ
  positive : ∀ j ∈ indices, 0 < order j
  c : ℕ → E × ℝ → ℝ
  analytic : ∀ j ∈ indices, AnalyticAt ℝ (c j) (a,0)
  unit : ∀ j ∈ indices, c j (a,0) ≠ 0
  expansion : ∀ᶠ z in 𝓝 ((a,(0:ℝ)),(0:ℝ)),
    f z = (∑ j ∈ indices, z.2^j*(z.1.2^order j*c j z.1)) +
      z.2^(m+1)*tail f (m+1) z

theorem Centered.data (h : Centered f a m) (hs : ∀ j < m, Settled (coeff f j) a) :
    Nonempty (Data f a m) := by
  let I := (Finset.range m).filter fun j => ¬∀ᶠ z in 𝓝 (a,(0:ℝ)), coeff f j z = 0
  have hb (j : ℕ) (hj : j ∈ I) := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hp (j : ℕ) (hj : j ∈ I) : ∃ (n : ℕ) (u : E × ℝ → ℝ), AnalyticAt ℝ u (a,0) ∧
      u (a,0) ≠ 0 ∧ (∀ᶠ z in 𝓝 (a,(0:ℝ)), coeff f j z = z.2^n*u z) :=
    (hs j (hb j hj)).resolve_left (Finset.mem_filter.mp hj).2
  choose! n u hu hn he using hp
  have hm (j : ℕ) (hj : j ∈ I) : 0 < n j := by
    by_contra! h₀
    have ht := (he j hj).self_of_nhds
    rw [(h.lower j (Nat.lt_succ_of_lt (hb j hj))).self_of_nhds,
      Nat.eq_zero_of_le_zero h₀,pow_zero,one_mul] at ht
    exact hn j hj ht.symm
  refine ⟨⟨h,I,hb,n,hm,u,hu,hn,?_⟩⟩
  have ha : ∀ᶠ y in 𝓝 (a,(0:ℝ)), ∀ j ∈ Finset.range m,
      coeff f j y = if j ∈ I then y.2^n j * u j y else 0 := by
    refine (eventually_all_finset _).mpr ?_
    intro j hj
    by_cases hi : j ∈ I
    · simp only [ite_eq_left hi]
      exact he j hi
    simp only [ite_eq_right hi]
    exact not_not.mp (fun h => hi (Finset.mem_filter.mpr ⟨hj,h⟩))
  have ht : Tendsto Prod.fst (𝓝 ((a,(0:ℝ)),(0:ℝ))) (𝓝 (a,(0:ℝ))) :=
    continuous_fst.tendsto _
  filter_upwards [Hadamard.expansion h.analytic (m+1),ht.eventually ha,
    ht.eventually h.missing] with z hz ha hm
  rw [hz,Finset.sum_range_succ,hm,smul_zero,add_zero,smul_eq_mul]
  congr 1
  rw [← Finset.sum_subset (show I ⊆ Finset.range m from Finset.filter_subset _ _)
    (fun j hj hi => by rw [ha j hj,ite_eq_right hi,smul_zero])]
  exact Finset.sum_congr rfl fun j hj => by
    rw [ha j (Finset.mem_filter.mp hj).1,ite_eq_left hj,smul_eq_mul]

theorem Centered.resolve (h : Centered f a m) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Data f y m) := by
  have hs := Detects.finite (Finset.range m) ha hd
    (f := coeff f) (fun j _ => analytic_coeff h.analytic j)
  exact (hs.and_eventually h.near).mono fun _ ⟨⟨hy,hj⟩,hg⟩ =>
    ⟨hy,hg.data (fun j h => hj j (Finset.mem_range.mpr h))⟩

end UniqueCFT.Rigidity.Newton
end
