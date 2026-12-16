module

public import UniqueCFT.Analysis.Rigidity.Arc.Uniformizer
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-! The finite jet homomorphisms of a DVR are continuous for the
maximal-ideal topology and compatible under truncation. At the
order of a prescribed nonzero element they retain that element
and kill its product with the entire maximal ideal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing Polynomial Filter
open scoped Topology

variable {F B : Type} [Field F] [CommRing B] [Algebra F B] [IsDomain B]
    [IsDiscreteValuationRing B] {π : B}
    (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)

namespace Uniformizer

theorem toJet_mem (hπ : Irreducible π) (n : ℕ) (x : B) :
    toJet hr hπ n x = 0 ↔ x ∈ maximalIdeal B ^ (n+1) := by
  rw [toJet_zero,hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem toJet_continuous (hπ : Irreducible π) (n : ℕ) [TopologicalSpace (Jet F n)] :
    @Continuous B (Jet F n) (maximalIdeal B).adicTopology _ (toJet hr hπ n) := by
  let _ := (maximalIdeal B).adicTopology
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_const_nhds.congr' ?_
  refine ((maximalIdeal B).hasBasis_nhds_adic x).eventually_iff.mpr ⟨n+1,trivial,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simp only [map_add,(toJet_mem hr hπ n y).mpr hy,add_zero]

theorem toJet_eval (hπ : Irreducible π) (n : ℕ) (p : F[X]) :
    toJet hr hπ n (aeval π p) = Jet.mk n p := by
  change equiv hr hπ n (Ideal.Quotient.mk ((maximalIdeal B)^(n+1)) (aeval π p)) = _
  rw [←hom_mk hπ]
  exact (AlgEquiv.ofBijective (hom F hπ n) (bijective hr hπ n)).symm_apply_apply (Jet.mk n p)

theorem toJet_truncate (hπ : Irreducible π) {m n : ℕ} (h : m ≤ n) (x : B) :
    Jet.truncate h (toJet hr hπ n x) = toJet hr hπ m x := by
  obtain ⟨p,hp⟩ := approximation hr hπ (n+1) x
  have he (k : ℕ) (hk : k ≤ n) : toJet hr hπ k x = Jet.mk k p := by
    rw [←toJet_eval hr hπ,←sub_eq_zero,←map_sub,toJet_zero]
    exact (pow_dvd_pow _ (Nat.succ_le_succ hk)).trans hp
  rw [he n le_rfl,he m h,Jet.truncate_mk]

end Uniformizer

include hr in
theorem separating_jet {h : B} (hh : h ≠ 0) :
    ∃ (n : ℕ) (f : B →ₐ[F] Jet F n),
      IsLocalHom f ∧ Function.Surjective f ∧ f h ≠ 0 ∧
      ∀ y ∈ maximalIdeal B, f (h*y) = 0 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hh hπ
  refine ⟨n,Uniformizer.toJet hr hπ n,Uniformizer.local_toJet hr hπ n,
    Uniformizer.toJet_surjective hr hπ n,?_,?_⟩
  · rw [ne_eq,Uniformizer.toJet_zero,hu,pow_succ,mul_comm (u : B),
      mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)]
    exact fun hd => hπ.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)
  intro y hy
  rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hy
  rw [Uniformizer.toJet_zero,pow_succ]
  exact mul_dvd_mul (by rw [hu]; exact dvd_mul_left _ _) hy

end UniqueCFT.Rigidity.Arc
end
