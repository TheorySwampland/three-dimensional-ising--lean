module

public import UniqueCFT.Conformal.Modular.Sector.Four
public import UniqueCFT.Geometry.Sector.Pair

/-!
# Reduction to the two openings of one round disk

The four products are noncommutative. Profiles sharing one angular
half have the same one-sided opening, so that adjacent inverse
factors cancel in the observed order.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector UniqueCFT.Modular.Inclusion MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {F A B C D : Profile} {R r : ℝ}

def opening (G : Ground H) (R : ℝ) (F : Profile) (r : ℝ) : Prop :=
  Identity G (2*R) ((2*R)⁻¹ • F) ((2*R)⁻¹ • pair unitRoof F)
    ((2*R)⁻¹ • pair F unitRoof) ((2*R)⁻¹ • unitRoof) r

private theorem cancel_pair {U : Type*} [Group U] {a b c d x y z w m : U}
    (h₁ : a * z⁻¹ = x * m⁻¹) (h₂ : b * z⁻¹ = y * m⁻¹)
    (h₃ : c * w⁻¹ = x * m⁻¹) (h₄ : d * w⁻¹ = y * m⁻¹) :
    a * b⁻¹ = c * d⁻¹ := by
  have he := congrArg₂ (fun u v : U => u * v⁻¹) (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using he

theorem opening.combine (h : Corners 1 1 0 A B C D)
    (ha : opening G R A r) (hb : opening G R B r) (hc : opening G R C r)
    (hd : opening G R D r) :
    Identity G (2*R) ((2*R)⁻¹ • A) ((2*R)⁻¹ • B) ((2*R)⁻¹ • C) ((2*R)⁻¹ • D) r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.pairs
  unfold opening Identity at ha hb hc hd
  rw [h₁,h₃] at ha
  rw [h₂] at hb
  rw [h₄] at hc
  exact cancel_pair ha hb hc hd

theorem diskLaw_of_opening (ho : ∀ {F : Profile}, Fits 1 1 0 F → Trimmed 1 1 0 F →
    ∀ᵐ R : ℝ, 0 < R → ∀ {r : ℝ}, 0 < r → opening G R F r) : DiskLaw G := by
  intro A B C D h ha hb hc hd
  filter_upwards [ho h.fit11 ha,ho h.fit01 hb,ho h.fit10 hc,ho h.fit00 hd] with R h₁ h₂ h₃ h₄
  intro hR r hr
  exact opening.combine h (h₁ hR hr) (h₂ hR hr) (h₃ hR hr) (h₄ hR hr)

end UniqueCFT.Modular.Sector
end
