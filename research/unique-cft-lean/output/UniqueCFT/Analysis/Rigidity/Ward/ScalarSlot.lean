module

public import UniqueCFT.Analysis.Rigidity.Ward.Slots
public import Mathlib.LinearAlgebra.Span.Defs

/-! Linearity of the Ward velocity in a single insertion, including
the generator on the changed slot. A spanning set of inputs suffices
to check an identity stable under addition and scalar multiplication
in every slot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place)
open Function (update)

variable {ι E F B W : Type*} [Fintype ι] [DecidableEq ι] [CommRing B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module B F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Module B W] [SMulCommClass ℝ B W]
    {K : Kernel ι F W} {D : F →L[ℝ] F} {x : Config ι}

omit [Fintype ι] [Module B F] [Module B W] [SMulCommClass ℝ B W] in
theorem Slots.slot_add (h : Slots K x) (D : F →L[ℝ] F)
    (v : ι → F) (i j : ι) (a b : F) :
    K x (slot D (update v i (a+b)) j) =
      K x (slot D (update v i a) j) + K x (slot D (update v i b) j) := by
  by_cases hj : j = i
  · subst j
    simp only [slot,Function.update_self,Function.update_idem,map_add,h.add]
  simp only [slot,Function.update_of_ne hj,Function.update_comm (Ne.symm hj),h.add]

omit [Module B F] [Module B W] [SMulCommClass ℝ B W] in
theorem Slots.drive_add (h : Slots K x) (Y : Velocity) (D : F →L[ℝ] F)
    (v : ι → F) (i : ι) (a b : F) :
    drive Y D K x (update v i (a+b)) =
      drive Y D K x (update v i a) + drive Y D K x (update v i b) := by
  simp only [drive,h.slot_add,h.add,smul_add,add_sub_add_comm,Finset.sum_add_distrib]

omit [Fintype ι] [SMulCommClass ℝ B W] [NormedSpace ℝ W] in
theorem slot_smul (hD : ∀ c : B, ∀ y, D (c • y) = c • D y)
    (hK : ∀ v i (c : B) y, K x (update v i (c • y)) = c • K x (update v i y))
    (v : ι → F) (i j : ι) (c : B) (a : F) :
    K x (slot D (update v i (c • a)) j) = c • K x (slot D (update v i a) j) := by
  by_cases hj : j = i
  · subst j
    simp only [slot,Function.update_self,Function.update_idem,hD,hK]
  simp only [slot,Function.update_of_ne hj,Function.update_comm (Ne.symm hj),hK]

theorem drive_smul (hD : ∀ c : B, ∀ y, D (c • y) = c • D y)
    (hK : ∀ v i (c : B) y, K x (update v i (c • y)) = c • K x (update v i y))
    (Y : Velocity) (v : ι → F) (i : ι) (c : B) (a : F) :
    drive Y D K x (update v i (c • a)) = c • drive Y D K x (update v i a) := by
  rw [drive,drive,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slot_smul hD hK,hK,smul_comm (3:ℝ) c,←smul_sub,smul_comm _ c]

omit [NormedSpace ℝ F] in
theorem slots_span [Nonempty E] (p : E → F) (hp : Submodule.span B (Set.range p) = ⊤)
    (P : (ι → F) → Prop) (he : ∀ v, P (p ∘ v))
    (ha : ∀ v i y z, P (update v i y) → P (update v i z) → P (update v i (y+z)))
    (hs : ∀ v i (c : B) y, P (update v i y) → P (update v i (c • y))) :
    ∀ v, P v := by
  classical
  suffices ∀ s : Finset ι, ∀ v, (∀ i ∉ s, v i ∈ Set.range p) → P v from
    fun v => this Finset.univ v (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro v hv
    choose u hu using fun i => hv i (Finset.notMem_empty _)
    exact (funext hu : p ∘ u = v) ▸ he u
  | @insert i s hi ih =>
    intro v hv
    have h₀ (y : E) : P (update v i (p y)) := by
      apply ih
      intro j hj
      by_cases he : j = i
      · rw [he,Function.update_self]
        exact Set.mem_range_self _
      rw [Function.update_of_ne he]
      exact hv j (by simp [he,hj])
    have h₁ : P (update v i (v i)) := by
      have hm : v i ∈ Submodule.span B (Set.range p) := by rw [hp]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun y _ => P (update v i y)) ?_ ?_
        (fun y z _ _ => ha v i y z) (fun c y _ => hs v i c y) hm
      · rintro _ ⟨y,rfl⟩
        exact h₀ y
      simpa only [zero_smul] using hs v i (0:B) _ (h₀ (Classical.arbitrary E))
    rwa [Function.update_eq_self] at h₁

end UniqueCFT.Rigidity.Ward
end
