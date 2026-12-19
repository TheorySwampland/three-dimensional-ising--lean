module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue.Time
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

/-! Sorting the background on either side of the insertion time.
Both orders and a positive gap persist as the center and background move. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter QFTInfra.Foundation
open scoped Topology

variable {n : ℕ}

private theorem sort_part {x : Config 2 n} (hx : Function.Injective fun i => x i 0)
    (P : Fin n → Prop) :
    ∃ (k : ℕ) (a : Fin k ≃ {i // P i}), StrictMono fun i => x (a i).val 0 := by
  classical
  let a := (Fintype.equivFin {i // P i}).symm
  obtain ⟨π, hπ⟩ := Tube.sort_time (fun i => x (a i).val)
    (hx.comp (Subtype.val_injective.comp a.injective))
  exact ⟨_, π.trans a, hπ⟩

/-- Separate the center from the two strictly ordered portions of the
background by a common positive gap, allowing either portion to be empty. -/
theorem layout {p : Point 2} {x : Config 2 n}
    (h : Function.Injective fun i : Fin (n + 1) => (Fin.cons p x : Config 2 (n + 1)) i 0) :
    ∃ (k m : ℕ) (e : (Fin k ⊕ Fin m) ≃ Fin n) (d : ℝ), 0 < d ∧
      ∀ᶠ q in 𝓝 (p,x),
        (StrictMono fun i => q.2 (e (.inl i)) 0) ∧
        (∀ i, q.2 (e (.inl i)) 0 < q.1 0 - d) ∧
        (StrictMono fun i => q.2 (e (.inr i)) 0) ∧
        ∀ i, q.1 0 + d < q.2 (e (.inr i)) 0 := by
  classical
  have hx : Function.Injective (fun i => x i 0) := by
    intro i j hij
    apply Fin.succ_injective n
    apply h
    simpa only [Fin.cons_succ] using hij
  have hp (i : Fin n) : x i 0 ≠ p 0 := by
    simpa only [Fin.cons_succ, Fin.cons_zero] using h.ne (Fin.succ_ne_zero i)
  let L (i : Fin n) := x i 0 < p 0
  obtain ⟨k, a, ha⟩ := sort_part hx L
  obtain ⟨m, b, hb⟩ := sort_part hx (fun i => ¬ L i)
  let e := (a.sumCongr b).trans (Equiv.sumCompl L)
  have hl (i : Fin k) : x (e (.inl i)) 0 < p 0 := (a i).property
  have hr (i : Fin m) : p 0 < x (e (.inr i)) 0 :=
    lt_of_le_of_ne (le_of_not_gt (b i).property) (hp _).symm
  -- Choose the gap by a finite intersection at zero, even for empty parts.
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdl : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d < p 0 - x (e (.inl i)) 0 :=
    eventually_all.mpr fun i => ht.eventually_lt_const (sub_pos.mpr (hl i))
  have hdr : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d < x (e (.inr i)) 0 - p 0 :=
    eventually_all.mpr fun i => ht.eventually_lt_const (sub_pos.mpr (hr i))
  obtain ⟨d, hd, h₁, h₂⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin).and (hdl.and hdr)).exists
  have hc (i : Fin n) : ContinuousAt (fun q : Point 2 × Config 2 n => q.2 i 0) (p,x) := by
    fun_prop
  have hc₀ : ContinuousAt (fun q : Point 2 × Config 2 n => q.1 0) (p,x) := by fun_prop
  have horder {r : ℕ} (u : Fin r → Fin n) (hu : StrictMono fun i => x (u i) 0) :
      ∀ᶠ q in 𝓝 (p,x), StrictMono fun i => q.2 (u i) 0 := by
    suffices hh : ∀ᶠ q in 𝓝 (p,x), ∀ i j : Fin r, i < j → q.2 (u i) 0 < q.2 (u j) 0 from
      hh.mono fun _ hq _ _ hij => hq _ _ hij
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((hc (u i)).eventually_lt (hc (u j)) (hu hij)).mono fun _ hj _ => hj
    exact Eventually.of_forall fun _ hij' => (hij hij').elim
  have hleft : ∀ᶠ q in 𝓝 (p,x), ∀ i, q.2 (e (.inl i)) 0 < q.1 0 - d :=
    eventually_all.mpr fun i => (hc (e (.inl i))).eventually_lt (hc₀.sub continuousAt_const)
      (lt_sub_iff_add_lt.mpr (lt_sub_iff_add_lt'.mp (h₁ i)))
  have hright : ∀ᶠ q in 𝓝 (p,x), ∀ i, q.1 0 + d < q.2 (e (.inr i)) 0 :=
    eventually_all.mpr fun i => (hc₀.add continuousAt_const).eventually_lt (hc (e (.inr i)))
      (lt_sub_iff_add_lt'.mp (h₂ i))
  exact ⟨k, m, e, d, hd, (horder (fun i => e (.inl i)) ha).and
    (hleft.and ((horder (fun i => e (.inr i)) hb).and hright))⟩

#check @layout
#print axioms layout

end StressTensor.IsingIII.OPE.Buffered.Observation
