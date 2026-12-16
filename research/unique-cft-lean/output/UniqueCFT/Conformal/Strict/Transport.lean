module

public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordDiagonalize

/-! From finite equality tests to a single representing operator.
The candidate is the composition of the two vacuum conjugations. It
does not depend on the tested matrix subfactor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open UniqueCFT.Modular Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H}

private theorem representative {Q L : VonNeumannAlgebra H} (h : Q ≤ L)
    (hQ : Cyclic Q Ω) (hQ' : Cyclic Q.commutant Ω)
    (hL : Cyclic L Ω) (hL' : Cyclic L.commutant Ω)
    {Z : H →L[ℂ] H} (hz : Z ∈ L) :
    ∃ Y ∈ Q, polar (standard hQ hQ') (Y Ω) = polar (standard hL hL') (Z Ω) := by
  let J := modularConjugation (standard hQ hQ')
  let K := modularConjugation (standard hL hL')
  have hk : K.push Z ∈ L.commutant := by
    rw [← conjugation_image hL hL']
    exact K.push_mem_image hz
  have hj : K.push Z ∈ J.image Q := by
    rw [show J.image Q = _ from conjugation_image hQ hQ']
    exact anti h hk
  refine ⟨J.push (K.push Z), (J.mem_image).mp hj, ?_⟩
  change J.act (J.push (K.push Z) Ω) = K.act (Z Ω)
  rw [Conjugation.push_apply, J.twice, show J.act Ω = Ω from modularConjugation_vacuum hQ hQ',
    Conjugation.push_apply, show K.act Ω = Ω from modularConjugation_vacuum hL hL']

/-- It suffices to compare a matrix-tested expectation for matching
polar vectors. Strong convergence of the testing operators is only
used at the vacuum. -/
theorem represents_of_finite (hΩ : ‖Ω‖ = 1)
    (hc : ∀ {Q L F : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n),
      n ≠ 0 → e.spectrum.Diagonal Ω → Q ≤ L → Apart F L →
      ∀ (hQ : Cyclic Q Ω) (hQ' : Cyclic Q.commutant Ω)
        (hL : Cyclic L Ω) (hL' : Cyclic L.commutant Ω),
        mutualInfo Ω F Q = mutualInfo Ω F L →
        ∀ {f Y Z}, f ∈ F → Y ∈ Q → Z ∈ L →
          polar (standard hQ hQ') (Y Ω) = polar (standard hL hL') (Z Ω) →
            expect Ω (f * Y) = expect Ω (f * Z)) :
    (spatialGain Ω).Represents Ω := by
  intro Q L X h ha hQ hX ht he Z hz
  have hL := hQ.mono h
  have hL' := hX.mono ha.symm
  have hQ' := hL'.mono (anti h)
  obtain ⟨Y,hy,hp⟩ := representative h hQ hQ' hL hL' hz
  refine ⟨Y,hy,fun f hf => ?_⟩
  have htest (F : VonNeumannAlgebra H) (hF : Factor F) (hf : F ≤ X)
      (g : H →L[ℂ] H) (hg : g ∈ F) : ⟪g Ω, Z Ω⟫_ℂ = ⟪g Ω, Y Ω⟫_ℂ := by
    have hFL := ha.symm.mono hf le_rfl
    have h₁ := hF.mutual_mono hΩ h hFL
    have h₂ : mutualInfo Ω F L ≤ mutualInfo Ω F Q := by
      apply sub_nonpos.mp
      apply ENNReal.ofReal_eq_zero.mp
      exact le_antisymm ((change_le hF hf Ω Q L).trans_eq he) bot_le
    obtain ⟨n,hn,⟨e⟩⟩ := hF
    obtain ⟨d,hd⟩ := Chart.exists_diagonal_chart Ω e
    rw [← expect_star_mul, ← expect_star_mul]
    exact (hc d hn hd h hFL hQ hQ' hL hL' (le_antisymm h₁ h₂) (star_mem hg) hy hz hp).symm
  obtain ⟨S,hs⟩ := spatial_approximable ht
  obtain ⟨g,_,hg,_,hu⟩ := hs.recover f hf
  exact tendsto_nhds_unique (((hu Ω).1.inner (tendsto_const_nhds (x := Z Ω))).congr
    fun n => htest _ (hs.factor n) (hs.subset n) _ (hg n))
    ((hu Ω).1.inner tendsto_const_nhds)

end UniqueCFT.Entropy.PulseWord.Algebra
end
