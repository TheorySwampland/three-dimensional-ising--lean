module

public import UniqueCFT.Analysis.Rigidity.Ward.Removable
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic.Positivity

/-! The regular part of a singular sequence on a compact set.
Uniqueness follows by composing two normalized difference operators
in either order, with no estimates on the discarded channels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Filter
open scoped Topology

variable {X Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set X} {u v : X → ℕ → V} {f g : X → V} {r : ℝ} {l : List ℝ}

def FinitePart (S : Set X) (u : X → ℕ → V) (f : X → V) : Prop :=
  ∃ l : List ℝ, 1 ∉ l ∧ TendstoUniformlyOn (fun n x => average l (u x) n) f atTop S

theorem uniform_coeff {B : ℝ} {a : X → ℝ}
    (h : TendstoUniformlyOn (fun n x => u x n) f atTop S)
    (hB : 0 < B) (ha : ∀ x ∈ S, ‖a x‖ ≤ B) :
    TendstoUniformlyOn (fun n x => a x • u x n) (fun x => a x • f x) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/B) (div_pos hε hB)] with n hn x hx
  rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right (ha x hx) dist_nonneg).trans_lt
    ((lt_div_iff₀' hB).mp (hn x hx))

theorem uniform_scale (h : TendstoUniformlyOn (fun n x => u x n) f atTop S) (a : ℝ) :
    TendstoUniformlyOn (fun n x => a • u x n) (fun x => a • f x) atTop S :=
  uniform_coeff (a := fun _ => a) h (show 0 < ‖a‖+1 by positivity)
    (fun _ _ => le_add_of_nonneg_right zero_le_one)

theorem average_uniformly (hl : 1 ∉ l)
    (h : TendstoUniformlyOn (fun n x => u x n) f atTop S) :
    TendstoUniformlyOn (fun n x => average l (u x) n) f atTop S := by
  induction l generalizing u with
  | nil => exact h
  | cons q l ih =>
    have hh : TendstoUniformlyOn (fun n x => u x (n+1)) f atTop S :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
        (tendsto_add_atTop_nat 1).eventually (Metric.tendstoUniformlyOn_iff.mp h ε he)
    obtain ⟨hq,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    apply ih (u := fun x => (1-q)⁻¹ • difference q (u x)) hl
    have ht := uniform_scale (u := fun x n => difference q (u x) n)
      (hh.sub (uniform_scale h q)) (1-q)⁻¹
    refine ht.congr_right fun x _ => ?_
    simp only [Pi.sub_apply,show f x - q • f x = (1-q) • f x by rw [sub_smul,one_smul],
      inv_smul_smul₀ (sub_ne_zero.mpr hq)]

theorem FinitePart.const (S : Set X) (f : X → V) :
    FinitePart S (fun x _ => f x) f := by
  refine ⟨[],by simp,Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun n x _ => ?_⟩
  simpa only [average_nil,dist_self] using hε

theorem FinitePart.comp (h : FinitePart S u f) (p : Y → X)
    {T : Set Y} (hp : MapsTo p T S) : FinitePart T (u ∘ p) (f ∘ p) := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,hl,(h.comp p).mono hp⟩

theorem FinitePart.unique (hf : FinitePart S u f) (hg : FinitePart S u g) :
    EqOn f g S := by
  obtain ⟨l,hl,h⟩ := hf
  obtain ⟨k,hk,t⟩ := hg
  intro x hx
  have ha := average_limit hk (u := average l (u x)) (h.tendsto_at hx)
  have hb := average_limit hl (u := average k (u x)) (t.tendsto_at hx)
  rw [average_commute] at ha
  exact tendsto_nhds_unique ha hb

theorem FinitePart.add (hu : FinitePart S u f) (hv : FinitePart S v g) :
    FinitePart S (u+v) (f+g) := by
  obtain ⟨l,hl,h⟩ := hu
  obtain ⟨k,hk,t⟩ := hv
  refine ⟨l++k,by simp [hl,hk],?_⟩
  have ha := average_uniformly (u := fun x => average l (u x)) hk h
  have hb := average_uniformly (u := fun x => average k (v x)) hl t
  refine (ha.add hb).congr (Eventually.of_forall fun n x _ => ?_)
  simp only [Pi.add_apply,map_add,average_append,
    average_commute k l (v x)]

theorem FinitePart.neg (hu : FinitePart S u f) : FinitePart S (-u) (-f) := by
  obtain ⟨l,hl,h⟩ := hu
  exact ⟨l,hl,h.neg.congr (Eventually.of_forall fun n x _ => by
    simp only [Pi.neg_apply,map_neg])⟩

theorem FinitePart.sub (hu : FinitePart S u f) (hv : FinitePart S v g) :
    FinitePart S (u-v) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact hu.add hv.neg

theorem FinitePart.smul (hu : FinitePart S u f) {a : X → ℝ} {B : ℝ}
    (hB : 0 < B) (ha : ∀ x ∈ S, ‖a x‖ ≤ B) :
    FinitePart S (fun x => a x • u x) (fun x => a x • f x) := by
  obtain ⟨l,hl,h⟩ := hu
  refine ⟨l,hl,(uniform_coeff (u := fun x => average l (u x)) h hB ha).congr ?_⟩
  exact Eventually.of_forall fun n x _ => by simp only [map_smul,Pi.smul_apply]

theorem FinitePart.scale (hu : FinitePart S u f) (a : ℝ) :
    FinitePart S (fun x => a • u x) (fun x => a • f x) :=
  hu.smul (a := fun _ => a) (show 0 < ‖a‖+1 by positivity)
    (fun _ _ => le_add_of_nonneg_right zero_le_one)

theorem FinitePart.sum {ι : Type*} {s : Finset ι} {U : ι → X → ℕ → V} {F : ι → X → V}
    (h : ∀ i ∈ s, FinitePart S (U i) (F i)) :
    FinitePart S (∑ i ∈ s, U i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact FinitePart.const S 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Removable.part (h : Removable S r u) (hr : r ∈ Ico 0 1) : FinitePart S u 0 := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,hl,h.uniform hr⟩

end UniqueCFT.Rigidity.Ward
end
