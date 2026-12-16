module

public import UniqueCFT.Conformal.Radial.MirrorField
import Mathlib.Tactic.Ring

/-! Parity projections on pointwise windows. The projected observation
remains a continuous bounded finite cylinder on the original ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open Coupling Coupling.Reserve MeasureTheory Filter
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {U : Set (Point 2)} {s : ℝ} {F G : TemperedField → ℝ}

def blend (c : ℝ) (F G : TemperedField → ℝ) (ω : TemperedField) : ℝ :=
  (1/2 : ℝ) * (F ω + c * G ω)

theorem blend_window (c : ℝ) (hf : Window U F) (hg : Window U G) :
    Window U (blend c F G) := by
  obtain ⟨ι,hi,f,A,C,hA,hC,rfl⟩ := hf
  obtain ⟨κ,hk,g,B,D,hB,hD,rfl⟩ := hg
  let L (x : (ι ⊕ κ) → ℝ) (i : ι) := x (.inl i)
  let R (x : (ι ⊕ κ) → ℝ) (j : κ) := x (.inr j)
  have hL : Continuous L := continuous_pi fun _ => continuous_apply _
  have hR : Continuous R := continuous_pi fun _ => continuous_apply _
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim f g,fun x => (1/2:ℝ)*(A (L x) + c * B (R x)),
    |(1/2:ℝ)| * (C + |c| * D),continuous_const.mul ((hA.comp hL).add
    (continuous_const.mul (hB.comp hR))),?_,rfl⟩
  intro x
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hC _) ?_))
    (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

theorem neg_window (hf : Window U F) : Window U (fun ω => F (-ω)) := by
  obtain ⟨ι,hi,f,A,C,hA,hC,rfl⟩ := hf
  exact ⟨ι,hi,f,fun x => A (-x),C,hA.comp continuous_neg,fun _ => hC _,rfl⟩

theorem central_window (hf : Window (inside s) F) :
    Window (inside s) (F ∘ central.sample) := by
  obtain ⟨ι,hi,f,A,C,hA,hC,rfl⟩ := hf
  have hg (i : ι) : tsupport ⇑(central.pull (f i).val) ⊆ inside s := by
    rw [show ⇑(central.pull (f i).val) = ⇑(f i).val ∘ ⇑central.motion from
      funext (central.pull_apply _),tsupport_comp_eq_preimage]
    intro x hx
    have he := (f i).property.2 hx
    simpa [inside,radius] using (show central.motion x ∈ inside s from he)
  let g (i : ι) : Cylinder.Test (inside s) :=
    ⟨central.pull (f i).val,central.pull_compact (f i).property.1,hg i⟩
  exact ⟨ι,hi,g,A,C,hA,hC,rfl⟩

def evenPart (F : TemperedField → ℝ) := blend 1 F (fun ω => F (-ω))

def oddPart (F : TemperedField → ℝ) := blend (-1) F (F ∘ central.sample)

theorem evenPart_window (hf : Window U F) : Window U (evenPart F) :=
  blend_window _ hf (neg_window hf)

theorem oddPart_window (hf : Window (inside s) F) : Window (inside s) (oddPart F) :=
  blend_window _ hf (central_window hf)

theorem evenPart_even (F : TemperedField → ℝ) : FieldEven (evenPart F) := by
  intro ω
  simp only [evenPart,blend,neg_neg]
  ring

theorem oddPart_odd (F : TemperedField → ℝ) : FieldOdd (oddPart F) := by
  intro ω
  simp only [oddPart,blend,Function.comp_apply,central_twice]
  ring

end UniqueCFT.Radial.Gap
end
