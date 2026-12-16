module

public import UniqueCFT.Entropy.TypeI.Reverse

/-! Slicing on the exterior side of a type I inclusion. Only the
prescribed test algebra has to be recovered. The argument does not
assume that the net acts irreducibly on the Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI.Split

open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q B T A V : VonNeumannAlgebra H}

theorem recover_test (s : Split P Q) (hb : B ≤ P) (ha : A ≤ P)
    (ht : T.commutant ≤ join B Q.commutant)
    (he : meet B (meet P T).commutant ≤ A.commutant) : A ≤ T := by
  rw [← T.commutant_commutant]
  apply Apart.symm
  intro x hx
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro y hy
  apply s.units.commute_of_coefficient (s.inner _ (ha hy))
  intro i j
  have hc : s.units.coefficient x i j ∈ (meet P T).commutant :=
    s.coefficient_commutant (le_meet.mp le_rfl).1
      (anti (le_meet.mp le_rfl).2 hx) i j
  exact VonNeumannAlgebra.mem_commutant_iff.mp
    (he ⟨s.coefficient_mem hb (ht hx) i j,hc⟩) y hy

theorem recover_outer [TopologicalSpace.SeparableSpace H]
    (s : Split P Q) (hq : Q ≤ V) (ha : A ≤ Q.commutant)
    (ht : T.commutant ≤ join P V.commutant)
    (he : A ≤ join V (meet Q.commutant T)) : A ≤ T := by
  classical
  rcases isEmpty_or_nonempty s.Index with hempty|hne
  · intro x _
    have hx : x = 0 := s.units.ext_left fun i => isEmptyElim i
    rw [hx]
    exact T.zero_mem
  have hu (i j : s.Index) : s.units.e i j ∈ P.commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hy => s.inner _ hy i j
  have hz (z) (h : s.units.Invariant z) : z ∈ Q.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact s.outer z h
  obtain ⟨t⟩ := split_of_inner s.units hu hz
  rw [join_comm] at ht
  rw [← P.commutant_commutant] at ht
  apply t.recover_test (anti hq) ha ht
  have hm := anti he
  rwa [commutant_join] at hm

end UniqueCFT.Entropy.TypeI.Split
end
