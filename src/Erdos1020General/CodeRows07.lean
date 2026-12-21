import Erdos1020General.CodeRows06

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr4816 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry711))
def expr4817 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry711))
def expr4823 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry863))
def expr4824 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry863))
def expr4827 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry808))
def expr4828 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry808))
def expr4830 : Term Entry := (.div (.add expr4827 expr4828) (.nat 2))
def expr4831 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry777))
def expr4832 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry777))
def expr4834 : Term Entry := (.div (.add expr4831 expr4832) (.nat 2))
def expr4838 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1358)) (.atom entry759))) (.nat 2))
def expr4839 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry791))
def expr4840 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry791))
def expr4843 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry833))
def expr4844 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry833))
def expr4846 : Term Entry := (.div (.add expr4843 expr4844) (.nat 2))
def expr4851 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry725))
def expr4852 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry725))
def expr4855 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry711))
def expr4856 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry711))
def expr4866 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry752))
def expr4867 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry752))
def expr4869 : Term Entry := (.div (.add expr4866 expr4867) (.nat 2))
def expr4870 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry771))
def expr4881 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry718))
def expr4882 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry718))
def expr4885 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry704))
def expr4886 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry704))
def baseBlocks1192 : List (Term Entry) := [
  (.div (.add expr4816 expr4817) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry863)) (.mul expr1899 (.atom entry863))) (.nat 2)),
  (.div (.add expr4823 expr4824) (.nat 2)), expr4830,
  expr4834, expr4838,
  (.div (.add expr4839 expr4840) (.nat 2)), expr4846,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1358)) (.atom entry846))) (.nat 2)), (.div (.add expr4851 expr4852) (.nat 2)),
  (.div (.add expr4855 expr4856) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry863)) (.mul expr1943 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry863)) (.mul expr1947 (.atom entry863))) (.nat 2)), expr4791,
  expr4795, expr4799,
  expr4869, (.div (.add expr4870 (.mul (.mul .one (.atom entry416)) (.atom entry784))) (.nat 2)),
  (.div (.add expr4800 (.mul (.mul .one (.atom entry416)) (.atom entry815))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry803)) (.mul (.mul .one (.atom entry416)) (.atom entry840))) (.nat 2)),
  (.div (.add expr4881 expr4882) (.nat 2)), (.div (.add expr4885 expr4886) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry808)) (.mul expr1899 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry808)) (.mul expr1941 (.atom entry808))) (.nat 2))]
def expr4898 : Term Entry := (.div (.add (.mul expr1899 (.atom entry777)) (.mul expr1899 (.atom entry777))) (.nat 2))
def expr4899 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry752))
def expr4900 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry752))
def expr4902 : Term Entry := (.div (.add expr4899 expr4900) (.nat 2))
def expr4903 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry771))
def expr4914 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry718))
def expr4915 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry718))
def expr4918 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry704))
def expr4919 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry704))
def expr4930 : Term Entry := (.div (.add (.mul expr1941 (.atom entry777)) (.mul expr1943 (.atom entry777))) (.nat 2))
def expr4933 : Term Entry := (.div (.add (.mul expr1947 (.atom entry777)) (.mul expr1947 (.atom entry777))) (.nat 2))
def expr4957 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry722))
def expr4958 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry722))
def expr4961 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry708))
def expr4962 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry708))
def baseBlocks1216 : List (Term Entry) := [
  expr4898, expr4830,
  expr4834, expr4838,
  expr4902, (.div (.add expr4903 (.mul (.mul .one (.atom entry1358)) (.atom entry784))) (.nat 2)),
  (.div (.add expr4839 (.mul (.mul .one (.atom entry1358)) (.atom entry815))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry803)) (.mul (.mul .one (.atom entry1358)) (.atom entry840))) (.nat 2)),
  (.div (.add expr4914 expr4915) (.nat 2)), (.div (.add expr4918 expr4919) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry808)) (.mul expr1943 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry808)) (.mul expr1947 (.atom entry808))) (.nat 2)),
  expr4930, expr4933,
  expr4807, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry815)) expr4801) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry812)) (.mul (.mul .one (.atom entry416)) (.atom entry771))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry810)) (.mul (.mul .one (.atom entry416)) (.atom entry755))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry813)) (.mul (.mul .one (.atom entry416)) (.atom entry787))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry827)) (.mul (.mul .one (.atom entry416)) (.atom entry827))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry829)) (.mul (.mul .one (.atom entry416)) (.atom entry842))) (.nat 2)), (.div (.add expr4957 expr4958) (.nat 2)),
  (.div (.add expr4961 expr4962) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry833)) (.mul expr1899 (.atom entry833))) (.nat 2))]
def expr5006 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry722))
def expr5007 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry722))
def expr5010 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry708))
def expr5011 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry708))
def expr5034 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry747))
def expr5035 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry747))
def baseBlocks1240 : List (Term Entry) := [
  (.div (.add (.mul expr1943 (.atom entry833)) (.mul expr1941 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry815)) (.mul expr1899 (.atom entry791))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry815)) (.mul expr1941 (.atom entry791))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry827)) (.mul expr1899 (.atom entry827))) (.nat 2)),
  expr4846, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry815)) expr4840) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry812)) (.mul (.mul .one (.atom entry1358)) (.atom entry771))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry810)) (.mul (.mul .one (.atom entry1358)) (.atom entry755))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry813)) (.mul (.mul .one (.atom entry1358)) (.atom entry787))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry827)) (.mul (.mul .one (.atom entry1358)) (.atom entry827))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry829)) (.mul (.mul .one (.atom entry1358)) (.atom entry842))) (.nat 2)), (.div (.add expr5006 expr5007) (.nat 2)),
  (.div (.add expr5010 expr5011) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry833)) (.mul expr1943 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry833)) (.mul expr1947 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry815)) (.mul expr1943 (.atom entry791))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry815)) (.mul expr1947 (.atom entry791))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry827)) (.mul expr1943 (.atom entry827))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry827)) (.mul expr1947 (.atom entry827))) (.nat 2)), expr4795,
  expr4799, expr4869,
  (.div (.add expr5034 expr5035) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry755)) (.mul (.mul .one (.atom entry416)) (.atom entry781))) (.nat 2))]
def expr5049 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry715))
def expr5050 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry715))
def expr5053 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry701))
def expr5054 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry701))
def expr5077 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry747))
def expr5078 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry747))
def expr5092 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry715))
def expr5093 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry715))
def expr5096 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry701))
def expr5097 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry701))
def baseBlocks1264 : List (Term Entry) := [
  (.div (.add expr4870 (.mul (.mul .one (.atom entry416)) (.atom entry812))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry773)) (.mul (.mul .one (.atom entry416)) (.atom entry837))) (.nat 2)),
  (.div (.add expr5049 expr5050) (.nat 2)), (.div (.add expr5053 expr5054) (.nat 2)),
  expr4898, (.div (.add (.mul expr1943 (.atom entry777)) (.mul expr1941 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry759)) (.mul expr1899 (.atom entry759))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry759)) (.mul expr1941 (.atom entry759))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry771)) (.mul expr1899 (.atom entry812))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry771)) (.mul expr1941 (.atom entry812))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry752)) (.mul expr1899 (.atom entry752))) (.nat 2)), expr4834,
  expr4838, expr4902,
  (.div (.add expr5077 expr5078) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry755)) (.mul (.mul .one (.atom entry1358)) (.atom entry781))) (.nat 2)),
  (.div (.add expr4903 (.mul (.mul .one (.atom entry1358)) (.atom entry812))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry773)) (.mul (.mul .one (.atom entry1358)) (.atom entry837))) (.nat 2)),
  (.div (.add expr5092 expr5093) (.nat 2)), (.div (.add expr5096 expr5097) (.nat 2)),
  expr4930, expr4933,
  (.div (.add (.mul expr1941 (.atom entry759)) (.mul expr1943 (.atom entry759))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry759)) (.mul expr1947 (.atom entry759))) (.nat 2))]
def expr5121 : Term Entry := (.mul (.mul .one .one) (.atom entry742))
def expr5123 : Term Entry := (.div (.add expr5121 expr5121) (.nat 2))
def expr5125 : Term Entry := (.mul (.mul .one .one) (.atom entry745))
def expr5127 : Term Entry := (.mul (.mul .one .one) (.atom entry778))
def expr5131 : Term Entry := (.mul (.mul .one .one) (.atom entry809))
def expr5135 : Term Entry := (.mul (.mul .one .one) (.atom entry750))
def expr5137 : Term Entry := (.mul (.mul .one .one) (.atom entry834))
def expr5141 : Term Entry := (.mul (.mul .one .one) (.atom entry712))
def expr5143 : Term Entry := (.div (.add expr5141 expr5141) (.nat 2))
def expr5145 : Term Entry := (.mul (.mul .one .one) (.atom entry698))
def expr5147 : Term Entry := (.div (.add expr5145 expr5145) (.nat 2))
def expr5173 : Term Entry := (.mul (.mul .one .one) (.atom entry741))
def expr5175 : Term Entry := (.div (.add expr5173 expr5173) (.nat 2))
def baseBlocks1288 : List (Term Entry) := [
  (.div (.add (.mul expr1941 (.atom entry771)) (.mul expr1943 (.atom entry812))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry771)) (.mul expr1947 (.atom entry812))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry752)) (.mul expr1943 (.atom entry752))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry752)) (.mul expr1947 (.atom entry752))) (.nat 2)),
  expr4636, expr4640,
  expr4644, expr5123,
  (.div (.add expr5125 expr5127) (.nat 2)), (.div (.add expr4661 expr5131) (.nat 2)),
  (.div (.add expr5135 expr5137) (.nat 2)), expr5143,
  expr5147, (.div (.add expr4867 expr4866) (.nat 2)),
  (.div (.add expr4900 expr4899) (.nat 2)), (.div (.add expr5035 expr5034) (.nat 2)),
  (.div (.add expr5078 expr5077) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry749)) (.mul (.mul (.atom entry416) .one) (.atom entry809))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry749)) (.mul (.mul (.atom entry1358) .one) (.atom entry809))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry744)) (.mul (.mul (.atom entry416) .one) (.atom entry744))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry744)) (.mul (.mul (.atom entry1358) .one) (.atom entry744))) (.nat 2)), expr5175,
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry863)) (.mul (.mul .one (.atom entry1341)) (.atom entry863))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry808)) (.mul (.mul .one (.atom entry1341)) (.atom entry808))) (.nat 2))]
def baseBlocks1312 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry777)) (.mul (.mul .one (.atom entry1341)) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1341)) (.atom entry759))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry791)) (.mul (.mul .one (.atom entry1341)) (.atom entry791))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry833)) (.mul (.mul .one (.atom entry1341)) (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1341)) (.atom entry846))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry725)) (.mul (.mul .one (.atom entry1341)) (.atom entry725))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry711)) (.mul (.mul .one (.atom entry1341)) (.atom entry711))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry863)) (.mul expr2301 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry863)) (.mul expr2307 (.atom entry863))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry808)) (.mul expr2301 (.atom entry808))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry808)) (.mul expr2307 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry833)) (.mul expr2301 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry833)) (.mul expr2307 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry777)) (.mul expr2301 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry777)) (.mul expr2307 (.atom entry777))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry752)) (.mul (.mul .one (.atom entry1341)) (.atom entry752))) (.nat 2)),
  (.div (.add (.mul expr2339 (.atom entry863)) (.mul expr2339 (.atom entry863))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry863)) (.mul (.mul .one (.atom entry1342)) (.atom entry863))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry808)) (.mul (.mul .one (.atom entry1342)) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry777)) (.mul (.mul .one (.atom entry1342)) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1342)) (.atom entry759))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry791)) (.mul (.mul .one (.atom entry1342)) (.atom entry791))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry833)) (.mul (.mul .one (.atom entry1342)) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1342)) (.atom entry846))) (.nat 2))]
def baseBlocks1336 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry725)) (.mul (.mul .one (.atom entry1342)) (.atom entry725))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry711)) (.mul (.mul .one (.atom entry1342)) (.atom entry711))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry863)) (.mul expr2383 (.atom entry863))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry863)) (.mul expr2389 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry808)) (.mul expr2383 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry808)) (.mul expr2389 (.atom entry808))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry833)) (.mul expr2383 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry833)) (.mul expr2389 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry777)) (.mul expr2383 (.atom entry777))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry777)) (.mul expr2389 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry752)) (.mul (.mul .one (.atom entry1342)) (.atom entry752))) (.nat 2)), (.div (.add (.mul expr2421 (.atom entry863)) (.mul expr2423 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2427 (.atom entry863)) (.mul expr2427 (.atom entry863))) (.nat 2)), expr4624,
  expr4627, expr4630,
  expr4630, expr4633,
  expr4636, expr4633,
  expr4636, expr4640,
  expr4644, expr4636]
def expr5351 : Term Entry := (.mul (.mul .one .one) (.atom entry762))
def baseBlocks1360 : List (Term Entry) := [
  expr4640, expr4644,
  expr5123, expr5175,
  (.div (.add expr4649 expr4649) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry766)) expr4655) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry763)) expr4661) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry761)) expr5125) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry760)) (.mul (.mul .one .one) (.atom entry743))) (.nat 2)), (.div (.add expr5351 expr5351) (.nat 2)),
  expr4647, expr4651,
  expr4657, expr4663,
  (.div (.add expr5127 expr5125) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry780)) (.mul (.mul .one .one) (.atom entry764))) (.nat 2)),
  expr4667, (.div (.add expr4694 expr4694) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry798)) expr4698) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry795)) expr4704) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry793)) expr5135) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry792)) (.mul (.mul .one .one) (.atom entry746))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry794)) (.mul (.mul .one .one) (.atom entry765))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry796)) (.mul (.mul .one .one) (.atom entry783))) (.nat 2))]
def expr5395 : Term Entry := (.mul (.mul .one .one) (.atom entry797))
def expr5403 : Term Entry := (.mul (.mul .one .one) (.atom entry768))
def expr5451 : Term Entry := (.mul (.mul .one .one) (.atom entry824))
def expr5455 : Term Entry := (.mul (.mul .one .one) (.atom entry823))
def baseBlocks1384 : List (Term Entry) := [
  (.div (.add expr5395 expr5395) (.nat 2)), expr4670,
  expr4673, expr4676,
  expr4680, (.div (.add expr5131 expr4661) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry811)) expr5403) (.nat 2)), expr4686,
  (.div (.add (.mul (.mul .one .one) (.atom entry814)) (.mul (.mul .one .one) (.atom entry800))) (.nat 2)), expr4689,
  expr4689, (.div (.add (.mul (.mul .one .one) (.atom entry822)) expr4684) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry819)) expr5403) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry817)) (.mul (.mul .one .one) (.atom entry753))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry816)) (.mul (.mul .one .one) (.atom entry748))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry818)) (.mul (.mul .one .one) (.atom entry767))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry820)) (.mul (.mul .one .one) (.atom entry785))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry821)) (.mul (.mul .one .one) (.atom entry799))) (.nat 2)),
  (.div (.add expr5451 expr5451) (.nat 2)), (.div (.add expr5455 expr5455) (.nat 2)),
  expr4692, expr4696,
  expr4700, expr4706]
def expr5479 : Term Entry := (.mul (.mul .one .one) (.atom entry858))
def expr5543 : Term Entry := (.mul (.mul .one .one) (.atom entry857))
def baseBlocks1408 : List (Term Entry) := [
  (.div (.add expr5137 expr5135) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry836)) (.mul (.mul .one .one) (.atom entry769))) (.nat 2)),
  expr4712, (.div (.add (.mul (.mul .one .one) (.atom entry839)) (.mul (.mul .one .one) (.atom entry801))) (.nat 2)),
  expr4716, (.div (.add (.mul (.mul .one .one) (.atom entry841)) (.mul (.mul .one .one) (.atom entry825))) (.nat 2)),
  expr4720, (.div (.add expr5479 expr5479) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry853)) (.mul (.mul .one .one) (.atom entry804))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry850)) (.mul (.mul .one .one) (.atom entry774))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry848)) (.mul (.mul .one .one) (.atom entry757))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry847)) (.mul (.mul .one .one) (.atom entry751))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry849)) (.mul (.mul .one .one) (.atom entry770))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry851)) (.mul (.mul .one .one) (.atom entry789))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry852)) (.mul (.mul .one .one) (.atom entry802))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry855)) (.mul (.mul .one .one) (.atom entry830))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry854)) (.mul (.mul .one .one) (.atom entry826))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry856)) (.mul (.mul .one .one) (.atom entry844))) (.nat 2)),
  (.div (.add expr5543 expr5543) (.nat 2)), expr4723,
  expr4726, expr4729,
  expr4732, expr5143]
def expr5547 : Term Entry := (.mul (.mul .one .one) (.atom entry714))
def expr5551 : Term Entry := (.mul (.mul .one .one) (.atom entry717))
def expr5555 : Term Entry := (.mul (.mul .one .one) (.atom entry721))
def expr5559 : Term Entry := (.mul (.mul .one .one) (.atom entry724))
def expr5563 : Term Entry := (.mul (.mul .one .one) (.atom entry700))
def expr5567 : Term Entry := (.mul (.mul .one .one) (.atom entry703))
def expr5571 : Term Entry := (.mul (.mul .one .one) (.atom entry707))
def expr5575 : Term Entry := (.mul (.mul .one .one) (.atom entry710))
def expr5579 : Term Entry := (.mul (.mul .one .one) (.atom entry1004))
def expr5581 : Term Entry := (.div (.add expr5579 expr5579) (.nat 2))
def expr5583 : Term Entry := (.mul (.mul .one .one) (.atom entry957))
def expr5585 : Term Entry := (.div (.add expr5583 expr5583) (.nat 2))
def baseBlocks1432 : List (Term Entry) := [
  (.div (.add expr5547 expr5547) (.nat 2)), expr4735,
  (.div (.add expr5551 expr5551) (.nat 2)), expr4738,
  (.div (.add expr5555 expr5555) (.nat 2)), expr4741,
  (.div (.add expr5559 expr5559) (.nat 2)), expr4745,
  expr4749, expr4753,
  expr4757, expr4761,
  expr5147, (.div (.add expr5563 expr5563) (.nat 2)),
  expr4765, (.div (.add expr5567 expr5567) (.nat 2)),
  expr4769, (.div (.add expr5571 expr5571) (.nat 2)),
  expr4773, (.div (.add expr5575 expr5575) (.nat 2)),
  expr4779, expr4783,
  expr5581, expr5585]

#print axioms baseBlocks1432
end Erdos1020.Slice.Traces.Moments.Code
