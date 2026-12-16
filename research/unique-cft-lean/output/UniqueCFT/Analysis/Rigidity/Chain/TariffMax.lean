module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! The free-end profit attains a maximum among paths with a fixed
number of edges in a compact set. A candidate path supplies the
nonemptiness even when the ambient set is not assumed inhabited. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β : ℝ}

private def paths (S : Set E) := {p : ℕ → E | ∀ i, p i ∈ S}

private def stop (n : ℕ) (p : ℕ → E) := fun i => p (min i n)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem stop_sum (f : E → E → ℝ) (n : ℕ) (p : ℕ → E) :
    (∑ i ∈ range n, f (stop n p i) (stop n p (i+1))) =
    ∑ i ∈ range n, f (p i) (p (i+1)) := by
  refine sum_congr rfl fun i hi => ?_
  have hh := mem_range.mp hi
  rw [stop,stop,min_eq_left hh.le,min_eq_left (show i+1 ≤ n from hh)]

private theorem continuous_profit (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hb : 0 < β) (ε : ℝ) (n : ℕ) :
    ContinuousOn (fun p => profit β ε v ω p n) (paths S) := by
  have hp (i : ℕ) : ContinuousOn (fun p : ℕ → E => p i) (paths S) :=
    (continuous_apply i).continuousOn
  have hω (i : ℕ) : ContinuousOn (fun p : ℕ → E => ω (p i)) (paths S) :=
    hw.comp (hp i) (fun _ h => h _)
  have hz (i : ℕ) : ContinuousOn (fun p : ℕ → E => v (p i)) (paths S) :=
    hv.comp (hp i) (fun _ h => h _)
  have hc (i : ℕ) : ContinuousOn (fun p : ℕ → E => cap β v (p i)) (paths S) :=
    (hz i).rpow_const (fun _ _ => Or.inr (by positivity))
  have h₁ : ContinuousOn (fun p => work ω p n) (paths S) := by
    unfold work
    apply continuousOn_finsetSum
    intro i _
    have hd := (hp (i+1)).sub (hp i)
    exact (((hω i).clm_apply hd).add ((hω (i+1)).clm_apply hd)).div_const 2
  have h₂ : ContinuousOn (fun p => expense (fee β ε v) p n) (paths S) := by
    unfold expense
    apply continuousOn_finsetSum
    intro i _
    have hd := ((hp (i+1)).sub (hp i)).norm
    have ha := (hz i).add (hz (i+1))
    have ht : 0 ≤ β/4 := by positivity
    have ha' := ha.rpow_const (fun _ _ => Or.inr ht)
    have hd' := hd.rpow_const (fun _ _ => Or.inr ht)
    exact (continuousOn_const.mul (ha.add (ha'.mul hd'))).mul hd
  exact ((h₁.abs.sub h₂).sub (hc 0)).sub (hc n)

theorem maximal (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hb : 0 < β) (ε : ℝ) (n : ℕ) (p : ℕ → E) (hp : ∀ i ≤ n, p i ∈ S) :
    ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧
      ∀ u : ℕ → E, (∀ i ≤ n, u i ∈ S) → profit β ε v ω u n ≤ profit β ε v ω q n := by
  have hK : IsCompact (paths S) := isCompact_pi_infinite fun _ => hs
  have hc (u : ℕ → E) (hm : ∀ i ≤ n, u i ∈ S) : stop n u ∈ paths S :=
    fun i => hm _ (min_le_right i n)
  obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn ⟨stop n p,hc p hp⟩
    (continuous_profit hv hw hb ε n)
  refine ⟨q,fun i _ => hq i,fun u hu => ?_⟩
  have ht := hmax (hc u hu)
  simpa only [Set.mem_ofPred_eq,profit,work,expense,stop_sum,
    show stop n u 0 = u 0 by simp [stop],show stop n u n = u n by simp [stop]] using ht

end UniqueCFT.Rigidity.Chain.Tariff
end
