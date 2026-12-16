module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogCost
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTelescope

/-! With no collapsed gaps, the reference logarithm at an interior
vertex can be taken from its preceding edge. Only the difference
between the two incident logarithms remains in the fee. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {s : Finset ℕ} {q : ℕ × ℕ}

def bendSites (s : Finset ℕ) : Finset ℕ :=
  (gaps s).image Prod.fst ∩ (gaps s).image Prod.snd

theorem bendSites_iff {i : ℕ} :
    i ∈ bendSites s ↔ (∃ u ∈ gaps s, u.2 = i) ∧ (∃ v ∈ gaps s, v.1 = i) := by
  rw [bendSites,mem_inter,mem_image,mem_image,and_comm]

theorem gap_fst_injective (s : Finset ℕ) : Set.InjOn Prod.fst (gaps s : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  apply gap_unique (k := a.1) ha hb
  · exact mem_Ico.mpr ⟨le_rfl,(mem_filter.mp ha).2.1⟩
  rw [he]
  exact mem_Ico.mpr ⟨le_rfl,(mem_filter.mp hb).2.1⟩

theorem gap_snd_injective (s : Finset ℕ) : Set.InjOn Prod.snd (gaps s : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  have h₁ := (mem_filter.mp ha).2.1
  have h₂ := (mem_filter.mp hb).2.1
  exact gap_unique (k := a.2-1) ha hb (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))

def prevLog (p : ℕ → E) (s : Finset ℕ) (i : ℕ) :=
  ∑ q ∈ gaps s, if q.2 = i then log ‖chord p q‖ else 0

def nextLog (p : ℕ → E) (s : Finset ℕ) (i : ℕ) :=
  ∑ q ∈ gaps s, if q.1 = i then log ‖chord p q‖ else 0

theorem prevLog_eq (p : ℕ → E) (hq : q ∈ gaps s) :
    prevLog p s q.2 = log ‖chord p q‖ := by
  rw [prevLog,sum_eq_single_of_mem q hq,ite_eq_left rfl]
  exact fun _ hr hn => ite_eq_right fun he => hn (gap_snd_injective s hr hq he)

theorem nextLog_eq (p : ℕ → E) (hq : q ∈ gaps s) :
    nextLog p s q.1 = log ‖chord p q‖ := by
  rw [nextLog,sum_eq_single_of_mem q hq,ite_eq_left rfl]
  exact fun _ hr hn => ite_eq_right fun he => hn (gap_fst_injective s hr hq he)

variable [InnerProductSpace ℝ E] {p : ℕ → E} {n : ℕ} {w : Fin (n+1) → ℝ}

theorem logPrice_turn (J : Fin (n+1) → E) (α : Fin (n+1) → ℝ)
    (hd : ∀ q ∈ gaps (sites Fin.val w), ‖chord p q‖ ≠ 0) :
    let s := sites Fin.val w
    ∃ h, Consistent p w h ∧ logPrice p J w α h =
      ∑ i ∈ bendSites s,
        |residual p Fin.val J w α i| * |prevLog p s i - nextLog p s i| := by
  intro s
  let r := residual p Fin.val J w α
  let t := (gaps s).image Prod.snd
  let h := fun i => if i ∈ t then prevLog p s i else nextLog p s i
  let f := fun i => |r i| * |prevLog p s i - nextLog p s i|
  refine ⟨h,fun q hq hz => (hd q hq hz).elim,?_⟩
  have he (q : ℕ × ℕ) (hq : q ∈ gaps s) :
      logFee p r h q = if q.1 ∈ t then f q.1 else 0 := by
    have hh : h q.2 = log ‖chord p q‖ := by
      rw [show h q.2 = prevLog p s q.2 from ite_eq_left (mem_image_of_mem Prod.snd hq)]
      exact prevLog_eq p hq
    rw [logFee,ite_eq_right (hd q hq),hh,sub_self,abs_zero,mul_zero,add_zero]
    by_cases hi : q.1 ∈ t
    · rw [ite_eq_left hi,show h q.1 = prevLog p s q.1 from ite_eq_left hi,
        abs_sub_comm,← nextLog_eq p hq]
    rw [ite_eq_right hi,show h q.1 = nextLog p s q.1 from ite_eq_right hi,
      nextLog_eq p hq,sub_self,abs_zero,mul_zero]
  have hx : bendSites s = ((gaps s).image Prod.fst).filter (· ∈ t) := by
    ext
    rw [bendSites,mem_inter,mem_filter]
  change (∑ q ∈ gaps s, logFee p r h q) = ∑ i ∈ bendSites s, f i
  rw [sum_congr rfl he,hx,sum_filter,sum_image (gap_fst_injective s)]

end UniqueCFT.Rigidity.Velocity.Circuit
end
