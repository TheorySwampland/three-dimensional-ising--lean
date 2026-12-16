module

public import UniqueCFT.Lattice.Report.Transition
public import UniqueCFT.Lattice.Report.Update
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The block formula is an update on the full fine alphabet. Its true
cell kernels are exactly the translated effective channels. Reindexing
only the active finite table avoids any measurable selection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Response.Block (Index Table U owner owner_eq translated_cell)
open Seam (cell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open scoped Classical

theorem Law.array_relabel {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (p : I → Law A) (q : J → Law A)
    (hp : ∀ i, p i = q (e i)) (T : (I → A) → Law B) :
    (Law.array q).bind (fun x => T (x ∘ e)) = (Law.array p).bind T := by
  ext b
  let u := Equiv.arrowCongr e.symm (Equiv.refl A)
  refine Fintype.sum_equiv u _ _ fun x => ?_
  have he : (Law.array q).mass x = (Law.array p).mass (x ∘ e) := by
    symm
    exact Fintype.prod_equiv e _ _ fun i => by rw [hp]; rfl
  exact congrArg (· * (T (x ∘ e)).mass b) he

theorem Update.next_bind {I O A : Type} [d : DecidableEq I] [Fintype A]
    {c : I → O} (T : Update c A A)
    (K : I → Instrument A) (a : A) (z : O) (σ : SpinConfiguration) :
    ((T.next K a z).kernel σ) =
      (Law.array (fun j : ↥(T.active z) => (K j.val).kernel σ)).bind
        ((T.compile (T.active z) a).law z) := by
  have h : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  rfl

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} {n : ℕ}

/-- Translation of the finite index set into its actual fine cell. -/
def offset (n : ℕ) (z : Site) : Index n ≃ ↥(cell n z) where
  toFun i := ⟨i.val + n • z, by rw [translated_cell, mem_translate, add_sub_cancel_right]; exact i.property⟩
  invFun i := ⟨i.val - n • z, mem_translate.mp (by rw [← translated_cell]; exact i.property)⟩
  left_inv i := Subtype.ext (sub_eq_iff_eq_add.mpr rfl)
  right_inv i := Subtype.ext (sub_add_cancel _ _)

variable (F : Formula φ r m) (hn : 0 < n) (t : ℝ) (H : A → ℝ)

/-- At each coarse cell evaluate the same formula on the centered
translate of its own fine table. -/
def update : Update (owner n) A A where
  active := cell n
  owner _ _ hi := owner_eq hn hi
  rule z x := F.block n t H (fun i => x (offset n z i).val)
  local_rule := by
    intro z x y h
    exact congrArg (F.block n t H) (funext fun i => h _ (offset n z i).property)

theorem compile_at (z : Site) (a : A) (x : ↥(cell n z) → A) :
    (((F.update hn t H).compile (cell n z) a).law z x) =
      F.block n t H (x ∘ offset n z) := by
  apply congrArg (F.block n t H)
  funext i
  simp only [Update.fill, dite_eq_left (offset n z i).property, Function.comp_apply]

theorem update_bind (K : Site → Instrument A) (a : A) (z : Site) (σ : SpinConfiguration) :
    (((F.update hn t H).next K a z).kernel σ) =
      (Law.array (fun j : ↥(cell n z) => (K j.val).kernel σ)).bind
        (fun x => F.block n t H (x ∘ offset n z)) :=
  ((F.update hn t H).next_bind K a z σ).trans
    (congrArg (Law.bind (Law.array (fun j : ↥(cell n z) => (K j.val).kernel σ)))
      (funext (F.compile_at hn t H z a)))

theorem offset_copies (s : ℕ) (K : Instrument A) (z : Site) (σ : SpinConfiguration)
    (i : Index n) :
    (Instrument.copies s K i.val).kernel (fun x => σ (x + (s*n) • z)) =
      (Instrument.copies s K (offset n z i).val).kernel σ := by
  change K.kernel (fun x => σ (x + s • i.val + (s*n) • z)) =
    K.kernel (fun x => σ (x + s • (i.val + n • z)))
  simp only [smul_add, mul_smul, add_assoc]

theorem update_kernel (s : ℕ) (K : Instrument A) (a : A) (z : Site) (σ : SpinConfiguration) :
    (((F.update hn t H).next (Instrument.copies s K) a z).kernel σ) =
      F.effective n t H (Instrument.copies s K) (fun x => σ (x + (s*n) • z)) := by
  let ρ := fun x => σ (x + (s*n) • z)
  let p := fun i : Index n => ((Instrument.copies s K i.val).kernel ρ)
  let q := fun j : ↥(cell n z) => ((Instrument.copies s K j.val).kernel σ)
  exact (F.update_bind hn t H (Instrument.copies s K) a z σ).trans
    (Law.array_relabel (offset n z) p q (offset_copies s K z σ) (F.block n t H))

end Formula

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : P.menu.I} {t : ℝ} (W : Allowed P s)

theorem advance_update (hn : 0 < n) (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n)
    (he : W.error n i t ≤ P.menu.slack) (a : P.menu.A) (z : Site) (σ : SpinConfiguration) :
    ((W.advance hi hf he).copies z).kernel σ =
      (((P.menu.rule i).update hn t P.menu.mark).next W.copies a z).kernel σ :=
  (W.advance_kernel hi hf he z σ).trans
    ((P.menu.rule i).update_kernel hn t P.menu.mark s (Instrument.onPattern W.table) a z σ).symm

end Allowed
end UniqueCFT.Report
end
