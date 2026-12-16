module

public import UniqueCFT.Lattice.Report.Null.LeadingInvariant
public import UniqueCFT.Lattice.Report.Null.QuotientParity
public import UniqueCFT.Lattice.Report.Null.TableParity
public import UniqueCFT.Lattice.Report.Null.Translate

/-! A leading translation difference of an even, inversion invariant
mark would have to come from an excluded parity sector. The spatial
symmetries only need to intertwine the transfer on the quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D
open scoped TensorProduct

variable {A E H N : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] [AddCommGroup N] [Module A N]
    {B : Base A} {D : Mode A E N H} {P : System B D}
    {T S I : Module.End A E} {b : ℕ}

def evenRead (S I : Module.End A E) (L : E →ₗ[A] H) : E →ₗ[A] H :=
  L.comp ((1+I).comp (1+S))

omit [Algebra ℝ A] in
theorem evenRead_apply (S I : Module.End A E) (L : E →ₗ[A] H) (x : E) :
    evenRead S I L x = L (x+S x) + L (I (x+S x)) := map_add L (x+S x) (I (x+S x))

structure QuotientSymmetry (P : System B D) (S : Module.End A E) : Prop where
  twice : ∀ x, S (S x) = x
  preserve : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ
  commute : ∀ x, S (P.R x) - P.R (S x) ∈ LinearMap.range P.σ

theorem Marker.even_invariant (m : Marker P)
    (hS : QuotientSymmetry P S) (hI : QuotientSymmetry P I) (hSI : ∀ x, S (I x) = I (S x))
    (ht : ∀ x ∈ LinearMap.range P.σ, T x ∈ LinearMap.range P.σ)
    (hr : ∀ x, T (P.R x) - P.R ((T^b) x) ∈ LinearMap.range P.σ)
    (hs : ∀ x, T (S x) = S (T x)) (hi : ∀ x, T (I (T x)) = I x)
    (hp : ∀ k : ℕ, 0 < k →
      NoLeading B (LinearMap.range P.σ) P.R S I ((b:A)^k*D.value) k H)
    (hk : ∃ n : ℕ, ∀ x, m.L (((T-1)^n) x) = 0) :
    ∀ x, evenRead S I m.L (T x) = evenRead S I m.L x := by
  obtain ⟨U,hU,hC⟩ := m.induced_mod S hS.commute hS.preserve
  obtain ⟨V,hV,hD⟩ := m.induced_mod I hI.commute hI.preserve
  have he (x : E) : evenRead S I m.L x = m.L x + U (m.L x) + V (m.L x + U (m.L x)) := by
    rw [evenRead_apply,hV,map_add,hU]
  refine leading_invariant m.Cbase ?_ ?_ ht hr hs hi ?_ ?_ hp ?_
  · intro x
    rw [he,he,m.LR,map_add m.C,hD,map_add m.C,hC]
  · intro x hx
    rw [he,m.toReadout.kill_range hx]
    simp
  · intro x
    rw [evenRead_apply,evenRead_apply,hS.twice,add_comm (S x) x]
  · intro x
    rw [evenRead_apply,evenRead_apply,hSI,← map_add I,hI.twice,add_comm]
  obtain ⟨n,hn⟩ := hk
  refine ⟨n,fun x => ?_⟩
  rw [he,hn]
  simp

variable {Y : Type}

theorem shiftA_spin (A : Type) [CommRing A] [Algebra ℝ A] (i : Site) (φ : Y → Y)
    (x : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i ((tableSpin φ).baseChange A x) =
      (tableSpin φ).baseChange A (shiftA A Y i x) := by
  have h : (shiftMap Y i).comp (tableSpin φ) = (tableSpin φ).comp (shiftMap Y i) := rfl
  have he := congrArg (LinearMap.baseChange A) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he
  exact LinearMap.congr_fun he x

theorem shiftA_invert (A : Type) [CommRing A] [Algebra ℝ A] (i : Site) (ι : Y → Y)
    (x : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i ((tableInvert ι).baseChange A (shiftA A Y i x)) = (tableInvert ι).baseChange A x := by
  have h : (shiftMap Y i).comp ((tableInvert ι).comp (shiftMap Y i)) = tableInvert ι := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun z => congrArg f.val (funext fun j => ?_))
    change ι (z (i + -(i+j))) = ι (z (-j))
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
  have he := congrArg (LinearMap.baseChange A) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he
  exact LinearMap.congr_fun he x

end UniqueCFT.Report.Null
end
