module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyRows

/-! The finite coefficient variables of the distinguished divisor and
all polynomial coordinates. Subtract the constant term of each input
coefficient before adjoining it as a new formal variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

abbrev CoeffVar (δ : Type) (n D : ℕ) := Fin n ⊕ δ × Fin D

namespace Universal

variable {σ δ : Type} {n D : ℕ}
    {A : Polynomial (MvPowerSeries σ ℂ)} {P : δ → Polynomial (MvPowerSeries σ ℂ)}
    {z : CoeffVar δ n D → MvPowerSeries σ ℂ}

theorem at_zero (p : Polynomial (MvPowerSeries σ ℂ)) :
    constantCoeff (fromPoly p) = constantCoeff (p.coeff 0) := by
  rw [← coeff_zero_eq_constantCoeff_apply,fromPoly_coeff,Finsupp.some_zero,
    Finsupp.zero_apply,coeff_zero_eq_constantCoeff_apply]

def divisor (z : CoeffVar δ n D → MvPowerSeries σ ℂ) :=
  principal (fun j => z (.inl j))

def origin (D : ℕ) (P : δ → Polynomial (MvPowerSeries σ ℂ)) (k : δ) (j : Fin D) :=
  constantCoeff ((P k).coeff j.val)

def part (c : δ → Fin D → ℂ) (z : CoeffVar δ n D → MvPowerSeries σ ℂ) (k : δ) :=
  row fun j => z (.inr (k,j)) + C (c k j)

def sample (n D : ℕ) (A : Polynomial (MvPowerSeries σ ℂ))
    (P : δ → Polynomial (MvPowerSeries σ ℂ)) : CoeffVar δ n D → MvPowerSeries σ ℂ
  | .inl j => A.coeff j.val
  | .inr (k,j) => (P k).coeff j.val - C (origin D P k j)

theorem sample_centered (hA : A.IsDistinguishedAt (maximalIdeal _)) (hn : A.natDegree = n)
    (P : δ → Polynomial (MvPowerSeries σ ℂ)) (D : ℕ) :
    ∀ i, constantCoeff (sample n D A P i) = 0 := by
  rintro (j|⟨k,j⟩)
  · exact (maximal_iff _).mp (hA.mem (j.isLt.trans_eq hn.symm))
  rw [sample,map_sub,constantCoeff_C,origin,sub_self]

theorem divisor_sample (hA : A.IsDistinguishedAt (maximalIdeal _)) (hn : A.natDegree = n)
    (P : δ → Polynomial (MvPowerSeries σ ℂ)) (D : ℕ) :
    divisor (sample n D A P) = A :=
  principal_recover hA.monic hn

theorem part_sample (hD : ∀ k, (P k).degree < D) (n : ℕ)
    (A : Polynomial (MvPowerSeries σ ℂ)) (k : δ) :
    part (origin D P) (sample n D A P) k = P k := by
  simp only [part,sample,sub_add_cancel]
  exact row_recover (hD k)

theorem divisor_degree (z : CoeffVar δ n D → MvPowerSeries σ ℂ) :
    (divisor z).natDegree = n := principal_degree _

theorem divisor_distinguished (hz : ∀ i, constantCoeff (z i) = 0) :
    (divisor z).IsDistinguishedAt (maximalIdeal _) := by
  refine ⟨⟨?_⟩,principal_monic _⟩
  intro i hi
  rw [divisor_degree] at hi
  rw [divisor,principal_coeff _ hi,maximal_iff]
  exact hz _

theorem divisor_centered (hp : 0 < n) (hz : ∀ i, constantCoeff (z i) = 0) :
    constantCoeff (fromPoly (divisor z)) = 0 := by
  rw [at_zero,divisor,principal_coeff _ hp]
  exact hz _

theorem part_centered {τ : Type} {P : δ → Polynomial (MvPowerSeries τ ℂ)}
    (hP : ∀ k, constantCoeff (fromPoly (P k)) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0) (k : δ) :
    constantCoeff (fromPoly (part (origin D P) z k)) = 0 := by
  rw [at_zero,part,row_coeff]
  split
  · rw [map_add,hz,constantCoeff_C,zero_add,origin]
    exact (at_zero (P k)).symm.trans (hP k)
  rw [map_zero]

end Universal
end UniqueCFT.Rigidity.Approx
end
