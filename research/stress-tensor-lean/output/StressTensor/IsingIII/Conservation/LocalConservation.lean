module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Definition
import StressTensor.IsingIII.Conservation.Contact.Main

/-! # Relative translations for an exactly conserved lattice current -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

/-- Conditional conservation implies zero response against arbitrary
exterior patterns for velocities constant near each observed site. -/
theorem relative_translation_contact {β : ℝ} (hβ : 0 < β) {m : ℕ} {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J))
    {S V : Finset Site} {G : Reading} {v : Site → ℝ}
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    ∃ L : ℕ, Contact β L (response J G V v) :=
  StressTensor.IsingIII.Conservation.Lattice.relative_contact
    (m := m) (J := J) (S := S) (V := V) (G := G) (v := v) hβ hJ hc hG hv hf

/-- When the two supports lie in a specified box, the size of the
response box is bounded explicitly. -/
theorem relative_translation_contact_at {β : ℝ} (hβ : 0 < β) {m : ℕ} {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J)) {K : ℕ}
    {S V : Finset Site} {G : Reading} {v : Site → ℝ} (hS : S ⊆ box K) (hV : V ⊆ box K)
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    Contact β (K + margin m) (response J G V v) :=
  StressTensor.IsingIII.Conservation.Lattice.relative_at
    (m := m) (J := J) (K := K) (S := S) (V := V) (G := G) (v := v) hβ hJ hc hS hV hG hv hf

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
