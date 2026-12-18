module

public import UniqueCFT.Observation.Priority
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Sort

/-! A priority on a larger finite label set restricts to a uniform
priority on any embedded subset. This applies to arbitrary dependent
readouts. The auxiliary permutation argument avoids factorial counts. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open UniqueCFT.Observation
open scoped BigOperators NNRat

variable {ι κ A : Type*} [Fintype ι] [Fintype κ]

private theorem compress (e : ι ↪ κ) (π : Priority κ) :
    ∃ τ : Priority ι, ∀ i j, τ i < τ j ↔ π (e i) < π (e j) := by
  let f : ι ↪ Fin (Fintype.card κ) := e.trans π.toEmbedding
  let S := Finset.univ.map f
  let g : ι → ↥S := fun i => ⟨f i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j he => f.injective (congrArg Subtype.val he), ?_⟩
    intro x
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp x.property
    exact ⟨i,Subtype.ext he⟩
  have hc : S.card = Fintype.card ι := by rw [Finset.card_map, Finset.card_univ]
  let a := S.orderIsoOfFin hc
  refine ⟨(Equiv.ofBijective g hg).trans a.symm.toEquiv,fun i j => ?_⟩
  exact a.symm.lt_iff_lt

variable [DecidableEq κ]

def restrictMask (e : ι ↪ κ) (P : Finset κ) : Finset ι :=
  Finset.univ.filter (fun i => e i ∈ P)

omit [Fintype κ] in
@[simp] theorem mem_restrictMask (e : ι ↪ κ) (P : Finset κ) (i : ι) :
    i ∈ restrictMask e P ↔ e i ∈ P := by simp [restrictMask]

variable [DecidableEq ι]

theorem uniform_predecessors [AddCommMonoid A] [Module ℚ≥0 A]
    (e : ι ↪ κ) (i : ι) (H : Finset ι → A) :
    (𝔼 π : Priority κ, H (restrictMask e (π.predecessors (e i)))) =
      𝔼 τ : Priority ι, H (τ.predecessors i) := by
  let : Nonempty (Priority κ) := ⟨Fintype.equivFin κ⟩
  let L (π : Priority κ) := H (restrictMask e (π.predecessors (e i)))
  let move (g : Equiv.Perm ι) : Equiv.Perm (Priority κ) :=
    Equiv.equivCongr (g.viaFintypeEmbedding e).symm (Equiv.refl _)
  calc
    _ = 𝔼 _g : Equiv.Perm ι, 𝔼 π : Priority κ, L π := (Fintype.expect_const _).symm
    _ = 𝔼 g : Equiv.Perm ι, 𝔼 π : Priority κ, L (move g π) := by
      exact Finset.expect_congr rfl fun g _ =>
        (Fintype.expect_equiv (move g) (fun π => L (move g π)) L (fun _ => rfl)).symm
    _ = 𝔼 π : Priority κ, 𝔼 g : Equiv.Perm ι, L (move g π) := Finset.expect_comm _ _ _
    _ = 𝔼 _π : Priority κ, 𝔼 τ : Priority ι, H (τ.predecessors i) := by
      refine Finset.expect_congr rfl fun π _ => ?_
      obtain ⟨τ,hτ⟩ := compress e π
      refine Fintype.expect_equiv (Equiv.equivCongr (Equiv.refl ι) τ) _ _ fun g => ?_
      apply congrArg H
      ext j
      simp only [mem_restrictMask, Priority.mem_predecessors, move,
        Equiv.equivCongr_apply_apply, Equiv.symm_symm, Equiv.refl_apply,
        Equiv.Perm.viaFintypeEmbedding_apply_image, hτ]
      rfl
    _ = _ := Fintype.expect_const _

omit [Fintype κ] in
@[simp] theorem restrictMask_insert (e : ι ↪ κ) (i : ι) (P : Finset κ) :
    restrictMask e (insert (e i) P) = insert i (restrictMask e P) := by
  ext j
  simp

theorem average_restrict [AddCommGroup A] [Module ℚ≥0 A]
    (e : ι ↪ κ) (L : Finset ι → A) (i : ι) :
    averageIncrement (fun P => L (restrictMask e P)) (e i) = averageIncrement L i := by
  simpa only [averageIncrement, cellIncrement, restrictMask_insert] using
    uniform_predecessors e i (cellIncrement L i)

end StressTensor.Affine.Exchange
end
