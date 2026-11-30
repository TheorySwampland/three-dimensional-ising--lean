module

public import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Fintype.Sort

/-! Coordinate ordering and the geometry of strict cuts at generic configurations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Set

/-- The labels have distinct projections onto each of the three coordinate axes. -/
def DistinctAxisProjections {n : ℕ} (x : Config 2 n) : Prop :=
  ∀ i : Fin 3, Function.Injective (fun a => x a i)

theorem DistinctAxisProjections.injective {n : ℕ} {x : Config 2 n}
    (h : DistinctAxisProjections x) : Function.Injective x :=
  fun _ _ he => h 0 (congrFun he 0)

/-- This locus is open, including the cases of zero or one label. -/
theorem isOpen_distinctAxisProjections (n : ℕ) :
    IsOpen {x : Config 2 n | DistinctAxisProjections x} := by
  let Pair := {p : Fin n × Fin n // p.1 ≠ p.2}
  have he : {x : Config 2 n | DistinctAxisProjections x} =
      ⋂ i : Fin 3, ⋂ p : Pair, {x : Config 2 n | x p.1.1 i ≠ x p.1.2 i} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i p he => p.2 (h i he),
      fun h i a b he => by_contra fun hab => h i ⟨(a,b), hab⟩ he⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun p =>
    (isClosed_eq ((continuous_apply i).comp (continuous_apply p.1.1))
      ((continuous_apply i).comp (continuous_apply p.1.2))).isOpen_compl

/-- Every excluded coordinate coincidence is a proper real hyperplane. -/
theorem ae_distinctAxisProjections (n : ℕ) :
    ∀ᵐ x : Config 2 n ∂volume, DistinctAxisProjections x := by
  have hd : ∀ᵐ x : Config 2 n ∂volume, ∀ (i : Fin 3) (a b : Fin n),
      a ≠ b → x a i ≠ x b i := by
    simp only [ae_all_iff]
    intro i a b hab
    let P := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Point 2)
    let L := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (P a - P b)
    have hL : LinearMap.ker L ≠ ⊤ := by
      intro hh
      have he := DFunLike.congr_fun (LinearMap.ker_eq_top.mp hh) (Pi.single a (1 : Point 2))
      simp [L, P, Ne.symm hab] at he
    have he : {x : Config 2 n | ¬ x a i ≠ x b i} = (LinearMap.ker L : Set (Config 2 n)) := by
      ext x
      simp [L, P, sub_eq_zero]
    rw [ae_iff, he]
    exact Measure.addHaar_submodule volume _ hL
  filter_upwards [hd] with x hx i a b he
  by_contra hn
  exact hx i a b hn he

/-- Rank the labels independently on each axis by their increasing coordinate. -/
theorem DistinctAxisProjections.exists_rank {n : ℕ} {x : Config 2 n}
    (h : DistinctAxisProjections x) :
    ∃ rank : Fin 3 → Equiv.Perm (Fin n),
      ∀ i, StrictMono (fun k => x ((rank i).symm k) i) := by
  classical
  suffices ho : ∀ i : Fin 3, ∃ e : Equiv.Perm (Fin n), StrictMono (fun k => x (e.symm k) i) from
    Classical.axiomOfChoice ho
  intro i
  let f (a : Fin n) := x a i
  let e : Fin n ≃ range f := Equiv.ofInjective f (h i)
  let s : Fin n ≃o range f := monoEquivOfFin _ ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  refine ⟨e.trans s.symm.toEquiv, ?_⟩
  intro a b hab
  change f (e.symm (s a)) < f (e.symm (s b))
  have he (v : range f) : f (e.symm v) = v.val := congrArg Subtype.val (e.apply_symm_apply v)
  rw [he, he]
  exact s.strictMono hab

/-- A suffix begins strictly above a real cut level. For the full suffix the
level can be placed below all labels. -/
theorem exists_strict_rank_cut {n : ℕ} (u : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (hs : StrictMono (fun k => u (e.symm k))) (k : Fin n) :
    ∃ a : ℝ, (∀ j, ¬ k ≤ e j → u j < a) ∧ (∀ j, k ≤ e j → a < u j) := by
  have hweak {p q : Fin n} (hpq : e p ≤ e q) : u p ≤ u q := by simpa using hs.monotone hpq
  by_cases hk : k.val = 0
  · refine ⟨u (e.symm k) - 1, fun j hj => False.elim (hj ?_), fun j hj => ?_⟩
    · exact Fin.le_def.mpr (by rw [hk]; omega)
    · exact lt_of_lt_of_le (by linarith) (hweak (by simpa using hj))
  · let p : Fin n := ⟨k.val - 1, by omega⟩
    have hpk : p < k := Fin.lt_def.mpr (by dsimp [p]; omega)
    obtain ⟨a, ha, hb⟩ := exists_between (hs hpk)
    refine ⟨a, fun j hj => ?_, fun j hj => ?_⟩
    · apply lt_of_le_of_lt _ ha
      apply hweak
      rw [e.apply_symm_apply]
      have hj' : (e j).val < k.val := Fin.lt_def.mp (lt_of_not_ge hj)
      exact Fin.le_def.mpr (by dsimp [p]; omega)
    · exact hb.trans_le (hweak (by simpa using hj))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
