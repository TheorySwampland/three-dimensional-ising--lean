module

public import UniqueCFT.Analysis.Rigidity.Newton.RootResolve
public import UniqueCFT.Analysis.Rigidity.Newton.Nearest
import UniqueCFT.Analysis.Rigidity.Newton.CoverUnit
import UniqueCFT.Analysis.Rigidity.Newton.Cover
import UniqueCFT.Analysis.Rigidity.Newton.Finite

/-! Resolution of an angular interval with nonvanishing endpoints.
Finite angular order bounds the induction. Each full-multiplicity
root is centered before rescaling, which makes every reduced face
have strictly smaller maximal multiplicity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {u L U : ℝ} {A : Set E}

theorem local_unit (hLU : L < U) (hu : u ∈ Icc L U)
    (hf : ∀ v ∈ Icc L U, AnalyticAt ℝ f ((a,0),v)) (hn : f ((a,0),u) ≠ 0)
    (m : ℕ) : LocalPattern A f a u L U m := by
  obtain ⟨l,w,hl,hw,h,ht,⟨p⟩⟩ := local_nonzero_pattern hLU hu hf hn
  refine ⟨l,w,hl,hw,h,ht,?_⟩
  filter_upwards [p.near] with y hy ha
  exact frequently_nhds_iff.mpr fun _ hh _ => ⟨y,hh,ha,⟨hy.choose.mono (Nat.zero_le _)⟩⟩

variable [FiniteDimensional ℝ E]

theorem solves (A : Set E) (m : ℕ) : Solves A m := by
  induction m with
  | zero =>
    intro a f L U ha hd hLU hf hl hu hj
    have hn (u : ℝ) (h : u ∈ Icc L U) : f ((a,0),u) ≠ 0 := by
      obtain ⟨k,hk,hj⟩ := hj u h
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact hj
    exact frequently_nhds_iff.mpr fun _ hh _ => ⟨a,hh,ha,nonzero_pattern hLU hf hn⟩
  | succ m ih =>
    intro a f L U ha hd hLU hf hl hu hj
    apply covered ha hLU hf
    intro u h
    by_cases hz : f ((a,0),u) = 0
    · have hi : u ∈ Ioo L U := ⟨lt_of_le_of_ne h.1 (by rintro rfl; exact hl hz),
        lt_of_le_of_ne h.2 (by rintro rfl; exact hu hz)⟩
      by_cases hk : ∃ k ≤ m, jet f k ((a,0),u) ≠ 0
      · exact local_drop ih ha hd hi (hf u h) hk
      push Not at hk
      obtain ⟨k,hk',hn⟩ := hj u h
      have he : k = m+1 := hk'.antisymm (Nat.succ_le_of_lt
        (lt_of_not_ge fun he => hn (hk _ he)))
      rw [he] at hn
      exact local_full ih hd hi (hf u h) (hk m le_rfl) hn
    exact local_unit hLU h hf hz _

theorem resolved (ha : a ∈ A) (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u))
    (hl : f ((a,0),L) ≠ 0) (hu : f ((a,0),U) ≠ 0) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Targets f y L U) := by
  obtain ⟨m,hm⟩ := finite_order hLU hf hl
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : ∀ᶠ y in 𝓝 a, ∀ u ∈ Icc L U, AnalyticAt ℝ f ((y,0),u) :=
    ht.eventually (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z u => AnalyticAt ℝ f (z,u)) fun u h => (hf u h).eventually_analyticAt)
  apply frequent_chain (solves A m ha hd hLU hf hl hu hm)
  filter_upwards [eventually_eventually_nhds.mpr hd,he] with y hdy hy hp
  exact (Classical.choice hp.2).targets hp.1 hdy hy hLU

theorem resolves (A : Set E) : Resolves A :=
  fun ha hd hf hl hu => resolved ha hd (by norm_num) hf hl hu

end UniqueCFT.Rigidity.Newton
end
