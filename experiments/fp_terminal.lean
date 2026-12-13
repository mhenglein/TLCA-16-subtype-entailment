import Subtail.FPDecision

/-! Exercise Finish with and without a guarded step, and the complete
terminal procedure when the only allowed promotion depth is zero. -/
namespace Subtail.FP.TerminalExamples
open RankQuery

def two : Instance 2 where
  initial := 1
  transitions := #v[(none,none),(some 0,none)]
  bad := #v[false,false]
  final := #v[true,false]
  flags := Vector.replicate 2 (Vector.replicate 2 false)

#guard terminal two
#guard !terminal { two with transitions := Vector.replicate 2 (none,none) }

def viaOne : Instance 3 where
  initial := 2
  transitions := #v[(none,none),(some 0,none),(none,some 1)]
  bad := Vector.replicate 3 false
  final := #v[true,false,false]
  flags := Vector.replicate 3 (Vector.replicate 3 false)

-- Completion by 1 stays below the reference endpoint. The candidate 0 hits it.
def completes (I : Instance 3) :=
  (finish I).check (prefixGraph I (oneLetter false 0 1))

#guard completes viaOne
#guard !completes { viaOne with bad := #v[false,false,true] }
#guard !completes { viaOne with transitions := #v[(none,none),(some 0,none),(some 1,none)] }
#guard !completes { viaOne with flags :=
  #v[#v[false,false,false],#v[false,false,false],#v[true,false,false]] }

end Subtail.FP.TerminalExamples
