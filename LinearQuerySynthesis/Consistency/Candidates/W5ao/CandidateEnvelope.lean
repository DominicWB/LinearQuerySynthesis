import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateData
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
namespace Data

structure Envelope (x : Data) : Prop where
  core : x.rc+(x.L.w+x.L.b+(x.rc+x.rc)+4)+(x.L.E+x.rc)+x.L.d*x.L.d*4+
    (x.L.s*x.L.s+x.L.s*x.L.s)+x.L.b+(x.L.base+x.zlen)≤x.N
  dec : (x.m+1).size+coeff decode_twin ≤ x.B
  pow : 2^x.m+x.m+2≤x.N
  exp : bndE x.L.d x.rc (x.L.E+x.rc)≤x.N
  src : (x.cell+x.w₀+x.L.W+1).size+coeff resizeTab_twin≤x.B
  circ : (x.L.base+x.zW).size+coeff compLets_twin≤x.B
  slot : (x.rc+1)*(x.L.d*x.L.d*4)+2*x.L.d*x.L.d+2*x.L.d+
    2*(dim x.Cf x.L.level+x.L.s)+x.rc+2≤x.N
  words : (x.L.base+x.fW).size+coeff compLetsOut_twin≤x.B
  shift : x.L.W+(x.L.b-x.L.e)+2≤x.N
  rho : (x.L.b+x.L.W+1).size+coeff rhoBits_twin≤x.B
  patch : (x.L.W+x.L.b+1).size+coeff patch_twin≤x.B
  gauss : x.gf+coeff gauss_twin≤x.B
  gateport : x.gf+coeff gport_twin≤x.B
  frontW : x.wr+(8*x.rW+(x.paW+x.gaW)+10)≤cFinal*x.F
  portW : x.wr+x.gpW≤cFinal*x.F
  bits : x.B≤(x.D+cFinal*x.F).size+cFinal

end Data
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
