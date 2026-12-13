import Subtail.FPDecision

open Subtail.ExplicitTopDecision

-- Repeat Examples16 on the separate fixed-point decision, including both consistency checks.
#guard Subtail.FP.Top.entailsCheck ([] : Input 0) .bot .top
#guard !Subtail.FP.Top.entailsCheck ([] : Input 0) .top (.prod .top .top)
#guard !Subtail.FP.Top.entailsCheck ([] : Input 0) (.prod .bot .bot) .bot

def x : Expr 2 := .var 0
def y : Expr 2 := .var 1

#guard !Subtail.FP.Top.entailsCheck [] .top x
#guard Subtail.FP.Top.entailsCheck [(x,y)] x y
#guard !Subtail.FP.Top.entailsCheck [(x,y)] y x
#guard Subtail.FP.Top.entailsCheck [(x,y)] (.prod x .bot) (.prod y .bot)
#guard Subtail.FP.Top.entailsCheck [(.top,x), (x,.prod y y)] .top .bot
#guard Subtail.FP.Top.entailsCheck [(.prod y y,x), (x,.bot)] .top .bot
#guard !Subtail.FP.Top.entailsCheck [(.prod x .bot,x)] x .bot
