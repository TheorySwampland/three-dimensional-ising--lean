module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-! A real augmentation and a nilpotent kernel suffice for the finite
order correction of a marked mode. The filtration is intrinsic and
does not use a choice of coordinates on the coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

structure Base (A : Type) [CommRing A] [Algebra ℝ A] where
  residue : A →ₐ[ℝ] ℝ
  order : ℕ
  nil : (RingHom.ker residue.toRingHom)^order = ⊥

namespace Base

variable {A : Type} [CommRing A] [Algebra ℝ A] (B : Base A)

abbrev ideal : Ideal A := RingHom.ker B.residue.toRingHom

def layer (E : Type) [AddCommGroup E] [Module A E] (k : ℕ) : Submodule A E :=
  B.ideal ^ k • (⊤ : Submodule A E)

variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module A E] [Module A F] [Module A G]
    {j k : ℕ} {x : E}

def Small (k : ℕ) (f : E →ₗ[A] F) : Prop := ∀ x, f x ∈ B.layer F k

@[simp] theorem layer_zero : B.layer E 0 = ⊤ := by
  rw [layer,pow_zero,Ideal.one_eq_top,Submodule.top_smul]

@[simp] theorem layer_order : B.layer E B.order = ⊥ := by
  rw [layer,ideal,B.nil,Submodule.bot_smul]

theorem layer_anti (h : j ≤ k) : B.layer E k ≤ B.layer E j :=
  Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

theorem layer_add : B.layer E (j+k) = B.ideal^j • B.layer E k := by
  rw [layer,pow_add,Submodule.mul_smul]
  rfl

theorem push (f : E →ₗ[A] F) (hx : x ∈ B.layer E k) : f x ∈ B.layer F k := by
  have h : (B.layer E k).map f ≤ B.layer F k := by
    rw [layer,Submodule.map_smul'',layer]
    exact Submodule.smul_mono le_rfl le_top
  exact h (Submodule.mem_map_of_mem hx)

variable {B} {f g : E →ₗ[A] F}

theorem Small.push (h : B.Small k f) (hx : x ∈ B.layer E j) :
    f x ∈ B.layer F (j+k) := by
  have he : (B.layer E j).map f ≤ B.layer F (j+k) := by
    rw [layer,Submodule.map_smul'',layer_add]
    exact Submodule.smul_mono le_rfl (Submodule.map_le_iff_le_comap.mpr fun y _ => h y)
  exact he (Submodule.mem_map_of_mem hx)

theorem Small.weaken (h : B.Small k f) (hj : j ≤ k) : B.Small j f :=
  fun x => B.layer_anti hj (h x)

theorem Small.order_eq_zero (h : B.Small B.order f) : f = 0 := by
  ext x
  simpa only [layer_order,Submodule.mem_bot,LinearMap.zero_apply] using h x

theorem Small.sub (h : B.Small k f) (h' : B.Small k g) : B.Small k (f-g) :=
  fun x => (B.layer F k).sub_mem (h x) (h' x)

theorem Small.add (h : B.Small k f) (h' : B.Small k g) : B.Small k (f+g) :=
  fun x => (B.layer F k).add_mem (h x) (h' x)

theorem Small.post (h : B.Small k f) (p : F →ₗ[A] G) : B.Small k (p.comp f) :=
  fun x => B.push p (h x)

theorem Small.pre (h : B.Small k f) (p : G →ₗ[A] E) : B.Small k (f.comp p) :=
  fun x => h (p x)

theorem Small.comp {p : F →ₗ[A] G} (h : B.Small k p) (hf : B.Small j f) :
    B.Small (j+k) (p.comp f) :=
  fun x => h.push (hf x)

end Base
end UniqueCFT.Report.Null
end
