import IsingI.Barrier.Response
import IsingI.Harnack.Point

example (V : Type*) [Fintype V] : IsingI.Harnack.Response V :=
  IsingI.Barrier.response

#print axioms IsingI.Barrier.one_add_half_pair_le_exp_P
#print axioms IsingI.Barrier.tendsto_exp_P_add_scaled
#print axioms IsingI.Barrier.exists_pair_max
#print axioms IsingI.Barrier.response_of_compensation
#print axioms IsingI.Barrier.response
#print axioms IsingI.Barrier.response_sSup
